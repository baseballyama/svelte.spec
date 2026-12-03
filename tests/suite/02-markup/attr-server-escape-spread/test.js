import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.escape', 'attr.server.spread', 'attr.server.serialize'],
	description: 'Values of spread properties and objects converted with ToString are escaped in server output, so quotes, ampersands and markup cannot break out of the attribute',
	kind: 'runtime',
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('div');
		assert.equal(target.querySelectorAll('script').length, 0);
		assert.equal(a.getAttribute('foo'), '"></div><script>alert(42)</script>');
		assert.equal(a.getAttribute('bar'), "'></div><script>alert(42)</script>");
		assert.equal(a.getAttribute('qux'), '&&&');
		assert.equal(a.getAttribute('quux'), '"><script>alert(42)</script>');
		assert.equal(b.getAttribute('title'), '"><script>alert(42)</script>');
	},
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		const [a, b] = root.querySelectorAll('div');
		assert.equal(root.querySelectorAll('script').length, 0);
		assert.equal(a.getAttribute('foo'), '"></div><script>alert(42)</script>');
		assert.equal(a.getAttribute('bar'), "'></div><script>alert(42)</script>");
		assert.equal(a.getAttribute('qux'), '&&&');
		assert.equal(a.getAttribute('quux'), '"><script>alert(42)</script>');
		assert.equal(b.getAttribute('title'), '"><script>alert(42)</script>');
	}
});
