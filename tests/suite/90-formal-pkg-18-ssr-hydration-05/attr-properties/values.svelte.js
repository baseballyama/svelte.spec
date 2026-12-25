/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	a: 'server',
	n: 1,
	u: undefined,
	f: true,
	g: false,
	o: { checked: true },
	p: { checked: false, title: 'server' },
	q: { value: 'server', title: 'x' }
});

export const client = {
	a: 'client',
	n: 0,
	u: 'client',
	f: false,
	g: true,
	o: { checked: false },
	p: { checked: true, title: 'client' },
	q: { value: 'client', title: 'y' }
};
