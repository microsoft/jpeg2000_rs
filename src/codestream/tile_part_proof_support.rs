#[cfg(verus_keep_ghost)]
verus! {
    // The existing POC model takes a native owner. When a 64-slot view is given,
    // choose its unique canonical off-stack owner; otherwise preserve the full view.
    pub(crate) closed spec fn tile_part_native_styles(raw: (u16, Seq<crate::specs::Part1ParsedCodingStyle>))
        -> ComponentCodingStyles
    {
        if raw.1.len() == MAX_COMPONENTS {
            choose|owner: ComponentCodingStyles|
                component_styles_canonical(&owner) && component_style_owner_view(&owner) == raw
        } else {
            choose|owner: ComponentCodingStyles| component_style_owner_view(&owner) == raw
        }
    }

    proof fn component_style_seq_injective_on_view(left: &ComponentCodingStyles, right: &ComponentCodingStyles)
        requires component_style_owner_view(left) == component_style_owner_view(right),
        ensures left.components == right.components,
            component_style_seq(left) == component_style_seq(right),
    {
        reveal(component_style_owner_view);
        reveal(parsed_coding_style_view);
        let lseq = component_style_seq(left);
        let rseq = component_style_seq(right);
        let lv = lseq.map_values(|style: CodingStyle| parsed_coding_style_view(style));
        let rv = rseq.map_values(|style: CodingStyle| parsed_coding_style_view(style));
        assert(lv == rv);
        assert forall|index: int| 0 <= index < lseq.len()
            implies lseq[index] == rseq[index] by {
            assert(lv[index] == rv[index]);
            assert(lv[index] == parsed_coding_style_view(lseq[index]));
            assert(rv[index] == parsed_coding_style_view(rseq[index]));
            assert(lseq[index].decomposition_directions@ == rseq[index].decomposition_directions@);
            assert(lseq[index].precinct_exponents@ == rseq[index].precinct_exponents@);
            assert(lseq[index].decomposition_directions == rseq[index].decomposition_directions);
            assert(lseq[index].precinct_exponents == rseq[index].precinct_exponents);
        }
        assert(lseq =~= rseq);
    }

    proof fn tile_part_native_styles_inverse(owner: &ComponentCodingStyles)
        requires component_styles_canonical(owner),
        ensures tile_part_native_styles(component_style_owner_view(owner)) == *owner,
    {
        reveal(tile_part_native_styles);
        reveal(component_style_owner_view);
        reveal(component_style_seq);
        reveal(component_styles_canonical);
        let raw = component_style_owner_view(owner);
        assert(raw.1.len() == MAX_COMPONENTS);
        assert(exists|value: ComponentCodingStyles|
            component_styles_canonical(&value) && component_style_owner_view(&value) == raw);
        let recovered = tile_part_native_styles(raw);
        assert(component_styles_canonical(&recovered) && component_style_owner_view(&recovered) == raw);
        component_style_seq_injective_on_view(&recovered, owner);
        let seq = component_style_seq(owner);
        match (&owner.overrides, &recovered.overrides) {
            (None, None) => {
                assert(seq[0] == recovered.default_style);
                assert(seq[0] == owner.default_style);
            }
            (None, Some(rec_ov)) => {
                let diff = choose|i: int| 0 <= i < MAX_COMPONENTS && rec_ov@[i] != recovered.default_style;
                assert(rec_ov@[0] == seq[0] && seq[0] == owner.default_style);
                assert(rec_ov@[diff] == seq[diff] && seq[diff] == owner.default_style);
                assert(false);
            }
            (Some(own_ov), None) => {
                let diff = choose|i: int| 0 <= i < MAX_COMPONENTS && own_ov@[i] != owner.default_style;
                assert(seq[0] == recovered.default_style);
                assert(seq[diff] == recovered.default_style);
                assert(seq[0] == owner.default_style);
                assert(seq[diff] == own_ov@[diff]);
                assert(false);
            }
            (Some(own_ov), Some(rec_ov)) => {
                assert(rec_ov@ =~= own_ov@);
                assert(**rec_ov == **own_ov);
                assert(*rec_ov == *own_ov);
                assert(recovered.default_style == rec_ov@[0]);
                assert(owner.default_style == own_ov@[0]);
            }
        }
    }

    pub(crate) proof fn tile_part_native_styles_view_eq(owner: &ComponentCodingStyles)
        ensures
            component_style_owner_view(&tile_part_native_styles(component_style_owner_view(owner)))
                == component_style_owner_view(owner),
            component_coding_style_count(&tile_part_native_styles(component_style_owner_view(owner)))
                == component_coding_style_count(owner),
            forall|c: u16|
                component_coding_style_result(&tile_part_native_styles(component_style_owner_view(owner)), c)
                    == component_coding_style_result(owner, c),
    {
        reveal(tile_part_native_styles);
        reveal(component_style_owner_view);
        reveal(component_style_seq);
        reveal(component_styles_canonical);
        reveal(component_coding_style_count);
        reveal(component_coding_style_result);
        let raw = component_style_owner_view(owner);
        let seq = component_style_seq(owner);
        assert(raw.1.len() == MAX_COMPONENTS);
        if exists|i: int| 0 <= i < MAX_COMPONENTS && #[trigger] seq[i] != seq[0] {
            let diff = choose|i: int| 0 <= i < MAX_COMPONENTS && #[trigger] seq[i] != seq[0];
            if owner.overrides.is_none() {
                assert(seq[0] == owner.default_style && seq[diff] == owner.default_style);
                assert(false);
            }
            let witness = ComponentCodingStyles {
                components: owner.components,
                default_style: seq[0],
                overrides: owner.overrides,
            };
            assert(component_styles_canonical(&witness));
            assert(component_style_seq(&witness) =~= seq);
            assert(component_style_owner_view(&witness) == raw);
        } else {
            let witness = ComponentCodingStyles {
                components: owner.components,
                default_style: seq[0],
                overrides: None,
            };
            assert(component_styles_canonical(&witness));
            assert(component_style_seq(&witness) =~= seq);
            assert(component_style_owner_view(&witness) == raw);
        }
        let recovered = tile_part_native_styles(raw);
        assert(component_style_owner_view(&recovered) == raw);
        component_style_seq_injective_on_view(&recovered, owner);
    }

    proof fn poc_validation_shape_congruent(
        offset: usize, layers: u16, left: &ComponentCodingStyles, right: &ComponentCodingStyles,
        component: u16, active: usize, maximum: u8,
    )
        requires
            component_coding_style_count(left) == component_coding_style_count(right),
            forall|c: u16| component_coding_style_result(left, c) == component_coding_style_result(right, c),
        ensures
            crate::specs::part1_poc_validation_shape(offset, layers, left, component, active, maximum)
                == crate::specs::part1_poc_validation_shape(offset, layers, right, component, active, maximum),
        decreases component_coding_style_count(left) - component,
    {
        reveal(crate::specs::part1_poc_validation_shape);
        if component < component_coding_style_count(left) {
            match component_coding_style_result(left, component) {
                Err(_) => {}
                Ok(style) => if style.decomposition_levels != u8::MAX {
                    let resolutions = (style.decomposition_levels + 1) as u8;
                    let amount = layers as int * resolutions as int;
                    if amount <= usize::MAX && active as int + amount <= usize::MAX {
                        poc_validation_shape_congruent(
                            offset, layers, left, right, (component + 1) as u16,
                            (active as int + amount) as usize,
                            if resolutions > maximum { resolutions } else { maximum },
                        );
                    }
                }
            }
        }
    }

    proof fn poc_mark_components_congruent(
        offset: usize, record: ProgressionChange, layers: u16,
        left: &ComponentCodingStyles, right: &ComponentCodingStyles,
        component: u16, owners: Seq<bool>, progress: (usize, bool),
    )
        requires
            component_coding_style_count(left) == component_coding_style_count(right),
            forall|c: u16| component_coding_style_result(left, c) == component_coding_style_result(right, c),
        ensures
            crate::specs::part1_poc_mark_components(offset, record, layers, left, component, owners, progress)
                == crate::specs::part1_poc_mark_components(offset, record, layers, right, component, owners, progress),
        decreases component_coding_style_count(left) - component,
    {
        reveal(crate::specs::part1_poc_mark_components);
        if component < component_coding_style_count(left) {
            match component_coding_style_result(left, component) {
                Err(_) => {}
                Ok(style) => if style.decomposition_levels != u8::MAX {
                    let resolutions = (style.decomposition_levels + 1) as u8;
                    let marked = crate::specs::part1_poc_mark_layers(
                        offset, record, (component, resolutions), layers, 0, owners, progress);
                    if let Ok(next) = marked.0 {
                        poc_mark_components_congruent(
                            offset, record, layers, left, right, (component + 1) as u16, marked.1, next);
                    }
                }
            }
        }
    }

    proof fn poc_admit_records_congruent(
        offset: usize, records: Seq<ProgressionChange>, layers: u16,
        left: &ComponentCodingStyles, right: &ComponentCodingStyles,
        maximum: u8, index: nat, owners: Seq<bool>,
    )
        requires
            component_coding_style_count(left) == component_coding_style_count(right),
            forall|c: u16| component_coding_style_result(left, c) == component_coding_style_result(right, c),
        ensures
            crate::specs::part1_poc_admit_records(offset, records, layers, left, maximum, index, owners)
                == crate::specs::part1_poc_admit_records(offset, records, layers, right, maximum, index, owners),
        decreases records.len() - index,
    {
        reveal(crate::specs::part1_poc_admit_records);
        if index < records.len() {
            let record = records[index as int];
            if !(record.layer_end == 0
                || record.component_start >= record.component_end || record.component_end > 16384
                || record.resolution_start >= record.resolution_end || record.resolution_end > 33)
            {
                poc_mark_components_congruent(offset, record, layers, left, right, 0, owners, (0, false));
                let marked = crate::specs::part1_poc_mark_record(offset, record, layers, left, owners);
                if matches!(marked.0, Ok(true)) {
                    poc_admit_records_congruent(offset, records, layers, left, right, maximum, index + 1, marked.1);
                }
            }
        }
    }

    pub(crate) proof fn tile_part_bitmap_styles_congruent(
        offset: usize, records: Seq<ProgressionChange>, layers: u16,
        owner: &ComponentCodingStyles, limits: &ResourceLimits,
        result: Result<(), DecodeError>,
    )
        ensures
            crate::specs::part1_validate_progression_changes(offset, records, layers, owner, limits)
                == crate::specs::part1_validate_progression_changes(
                    offset, records, layers, &tile_part_native_styles(component_style_owner_view(owner)), limits),
            crate::specs::part1_bitmap_result(offset, records, layers, owner, limits, result)
                == crate::specs::part1_bitmap_result(
                    offset, records, layers, &tile_part_native_styles(component_style_owner_view(owner)), limits, result),
    {
        let native = tile_part_native_styles(component_style_owner_view(owner));
        tile_part_native_styles_view_eq(owner);
        reveal(crate::specs::part1_validate_progression_changes);
        reveal(crate::specs::part1_bitmap_result);
        poc_validation_shape_congruent(offset, layers, owner, &native, 0, 0, 0);
        if records.len() > 0 {
            if let Ok(shape) = crate::specs::part1_poc_validation_shape(offset, layers, owner, 0, 0, 0) {
                poc_admit_records_congruent(
                    offset, records, layers, owner, &native, shape.1, 0,
                    Seq::new(shape.0 as nat, |index: int| false),
                );
            }
        }
        assert forall|events: Seq<crate::specs::Part1ColdStorageEvent>|
            crate::specs::part1_bitmap_run(offset, records, layers, owner, limits, events)
                == crate::specs::part1_bitmap_run(offset, records, layers, &native, limits, events) by {}
    }

    pub(crate) closed spec fn tile_part_payload_view(value: &TilePartPayload<'_>)
        -> crate::specs::Part1TilePartPayload
    {
        crate::specs::Part1TilePartPayload {
            tile_index: value.tile_index, tile_part_index: value.tile_part_index, tile_part_count: value.tile_part_count,
            coding_style: parsed_coding_style_view(value.coding_style), quantization: quantization_view(&value.quantization),
            component_coding_styles: component_style_owner_view(&value.component_coding_styles),
            component_quantizations: parsed_quantization_owner_view(&value.component_quantizations),
            roi_shifts: roi_shifts_view(&value.roi_shifts),
            progression_changes: progression_changes_view(&value.progression_changes),
            multiple_component_transform: match value.multiple_component_transform {
                None => None, Some(transform) => Some(multiple_component_transform_view(&transform)),
            },
            part2_extensions: owned_extensions_view(&value.part2_extensions),
            packet_lengths: packet_lengths_view(&value.packet_lengths),
            packed_packet_headers: packed_packet_headers_view(&value.packed_packet_headers),
            has_progression_marker: value.has_progression_marker,
            has_functional_header_marker: value.has_functional_header_marker,
            has_roi_marker: value.has_roi_marker, data: value.data@,
        }
    }

    pub(crate) open spec fn tile_parts_payload_view(parts: Seq<TilePartPayload<'_>>)
        -> Seq<crate::specs::Part1TilePartPayload> {
        parts.map_values(|part: TilePartPayload<'_>| tile_part_payload_view(&part))
    }

    closed spec fn tile_part_read_outcome(
        result: Result<(TilePartPayload<'_>, MctParameters, Part2Extensions), DecodeError>,
    ) -> crate::specs::Part1TilePartResult {
        match result {
            Err(error) => Err(error),
            Ok((payload, parameters, extensions)) => Ok((
                tile_part_payload_view(&payload), mct_parameters_view(&parameters), owned_extensions_view(&extensions),
            )),
        }
    }
}
