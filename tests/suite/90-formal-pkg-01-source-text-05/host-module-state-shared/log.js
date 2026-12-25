const text = (value) => (typeof value === 'function' ? '[function]' : String(value));

/** The statement k of a script starts. */
export const item = (file, script, k) => console.log(`item ${file} ${script} ${k}`);

/** A script or a function outputs a value. */
export const log = (value) => console.log(`log ${text(value)}`);

/** Expression k of a template or effect is evaluated. */
export const show = (file, k, value) => (console.log(`show ${file} ${k} ${text(value)}`), text(value));
