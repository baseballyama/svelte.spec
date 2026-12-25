/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	a: 'x'.repeat(131072) + 'server',
	b: 'server',
	c: 'z'.repeat(131072) + 'server',
	yes: true
});

export const client = { a: 'y'.repeat(70000), b: 'client', c: 'z'.repeat(131072) + 'server', yes: true };
