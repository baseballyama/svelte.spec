/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: 'x'.repeat(65536) + 'end', b: 'b' });

export const client = { a: 'x'.repeat(65536) + 'end', b: 'b' };
