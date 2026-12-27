/** The code of the page, and the expressions that the test looks at. */
export const page = {};
/** The instance of the child component that was created last, if it exists. */
export const child = { name: null };

/** Records a call of a getter or a setter. */
export const log = (name, v) => console.log([name, v]);
