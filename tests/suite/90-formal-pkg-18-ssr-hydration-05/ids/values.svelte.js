/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: 'server', yes: true, other: true });

export const client = { a: 'client', yes: true, other: false };
