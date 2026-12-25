/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: 'server', yes: true, o: { title: 'server' } });

export const client = { a: 'server', yes: false, o: { title: 'server' } };
