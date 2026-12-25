/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({ a: '<b data-raw="">a &amp; b</b>', t: 'server', e: null });

export const client = { a: '<b data-raw="">a &amp; b</b>', t: 'client', e: '' };
