use crate::DecodeError;
use std::cell::Cell;

std::thread_local! {
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
}

pub(crate) fn active() -> bool {
    ACTIVE.with(Cell::get)
}

pub(crate) fn with_policy<T>(
    operation: impl FnOnce() -> Result<T, DecodeError>,
) -> Result<T, DecodeError> {
    struct Restore(bool);

    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.with(|flag| flag.set(self.0));
        }
    }

    let _scope = Restore(ACTIVE.with(|flag| flag.replace(true)));
    operation()
}
