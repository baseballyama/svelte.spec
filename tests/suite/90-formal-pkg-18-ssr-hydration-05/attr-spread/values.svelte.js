/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	a: 'server',
	o: { id: 'server', title: 'server', 'data-n': 1, 'data-m': 'server' },
	p: { id: 'server p', role: 'note' },
	q: { disabled: true, 'data-x': 'spread' }
});

export const client = {
	a: 'client',
	o: { title: 'client', id: undefined, 'data-n': 0, 'data-m': null, 'data-new': false },
	p: { role: 'none', id: 'client p' },
	q: { disabled: false, 'data-x': 'spread client', 'data-y': '' }
};
