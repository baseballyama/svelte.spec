import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.syntax.name'],
	description: 'Attribute names extend to white space, `/`, `>`, quotes or `=`; `,`, `<` and `` ` `` are part of the name, on the client, on the server and after hydration',
	kind: 'runtime',
	html: '<div a,b="1" c`d=""></div><div x<y="2"></div>',
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('div');
		assert.equal(a.getAttribute('a,b'), '1');
		assert.equal(a.getAttribute('c`d'), '');
		assert.equal(b.getAttribute('x<y'), '2');
	}
});
