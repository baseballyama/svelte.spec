/** What the components read: the values of the server render, until the test sets those of the client. */
export const v = $state({
	a: '<b data-raw="">a</b>',
	b: '<b data-raw="">b</b>',
	same: '<b data-raw="">same</b>',
	yes: true
});

export const client = {
	a: '<b data-raw="">a2</b>',
	b: '<b data-raw="">b2</b>',
	same: '<b data-raw="">same</b>',
	yes: false
};
