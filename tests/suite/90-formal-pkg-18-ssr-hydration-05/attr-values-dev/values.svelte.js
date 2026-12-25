/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: 'server', b: 'server', c: undefined, d: null, n: 1, f: true, g: false });

export const client = { a: 'client', b: null, c: 'client', d: 'client', n: 0, f: false, g: true };
