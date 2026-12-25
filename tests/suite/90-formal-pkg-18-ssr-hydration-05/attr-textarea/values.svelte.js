/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: 'server', n: 1, x: 'server', y: 'server', add: null, same: 'same' });

export const client = { a: 'client', n: 0, x: null, y: undefined, add: 'client', same: 'same' };
