import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.runtime.node', 'text.server.escape', 'attr.eval.concatenation'],
	description: 'Backticks, `${` sequences and backslashes in text and attribute values are rendered literally, on the client and on the server',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('p');
		assert.equal(a.textContent, '`${foo} \\ x');
		assert.equal(a.getAttribute('title'), '`${foo}\\ x');
		assert.equal(b.textContent, '`tim$es` ${a} \\n');
		assert.equal(b.getAttribute('title'), '${inject}');
	},
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		const [a, b] = root.querySelectorAll('p');
		assert.equal(a.textContent, '`${foo} \\ x');
		assert.equal(a.getAttribute('title'), '`${foo}\\ x');
		assert.equal(b.textContent, '`tim$es` ${a} \\n');
		assert.equal(b.getAttribute('title'), '${inject}');
	}
});
