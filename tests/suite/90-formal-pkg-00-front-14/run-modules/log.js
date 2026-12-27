const text = (value) => (typeof value === 'function' ? '[function]' : String(value));

/** The output of a module. */
export const log = (value) => console.log(text(value));
