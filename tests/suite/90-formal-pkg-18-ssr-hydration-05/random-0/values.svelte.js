/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	a: 'server a',
	b: 'server b',
	n: 1,
	z: 'server z',
	f: true,
	g: true,
	yes: true,
	s: 'https://a.test/server',
	same: 'https://a.test/same',
	h: '<b data-raw="">server</b>',
	k: '<b data-raw="">same</b>',
	o: { title: 'server', 'data-o': 1, 'data-p': 'server' }
});

export const client = {
	a: 'client a',
	b: 'client b',
	n: 2,
	z: 'client z',
	f: false,
	g: true,
	yes: true,
	s: 'https://a.test/client',
	same: 'https://a.test/same',
	h: '<b data-raw="">server</b>',
	k: '<b data-raw="">same</b>',
	o: { 'data-p': null, title: 'client', 'data-o': 2, 'data-q': 'client' }
};
