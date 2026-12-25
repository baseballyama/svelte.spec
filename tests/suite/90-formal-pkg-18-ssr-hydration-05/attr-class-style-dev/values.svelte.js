/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	t: 'server',
	c: 'a server',
	cn: 'server',
	cu: 'server',
	ce: 'server',
	cadd: null,
	c0: 1,
	s: 'color: red;',
	sn: 'color: red;',
	su: 'color: red;',
	sadd: null,
	o: { class: 'server', style: 'color: red;' },
	o2: { class: null, style: 'color: red;' }
});

export const client = {
	t: 'client',
	c: 'client a',
	cn: null,
	cu: undefined,
	ce: '',
	cadd: 'client',
	c0: 0,
	s: 'color: green;',
	sn: null,
	su: undefined,
	sadd: 'color: green;',
	o: { class: 'client', style: 'color: green;' },
	o2: { class: 'client', style: null }
};
