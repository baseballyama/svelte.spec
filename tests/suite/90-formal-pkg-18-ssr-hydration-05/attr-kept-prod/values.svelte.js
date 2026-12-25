/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	a: 'https://a.test/server',
	b: 'https://a.test/server 1x',
	x: 'server',
	same: 'https://a.test/same',
	o: { src: 'https://a.test/server', title: 'server' }
});

export const client = {
	a: 'https://a.test/client',
	b: 'https://a.test/client 1x',
	x: 'client',
	same: 'https://a.test/same',
	o: { src: 'https://a.test/client', title: 'client' }
};
