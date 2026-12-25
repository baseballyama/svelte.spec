/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: 'https://a.test/x', h: '<b data-raw="">b</b>', o: { title: 't', 'data-n': 0 } });

export const client = { a: 'https://a.test/x', h: '<b data-raw="">b</b>', o: { title: 't', 'data-n': 0 } };
