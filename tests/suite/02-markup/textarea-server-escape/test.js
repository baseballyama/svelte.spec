import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.textarea.server', 'html.textarea.dynamic-content', 'text.server.escape'],
	description: 'The value of a textarea is escaped in server output, so markup in it stays text',
	kind: 'runtime',
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('textarea');
		const expected = `test'"></textarea><script>alert('BIM');</script>`;
		assert.equal(a.value, expected);
		assert.equal(b.value, expected);
		assert.equal(target.querySelectorAll('script').length, 0);
	},
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		const [a, b] = root.querySelectorAll('textarea');
		const expected = `test'"></textarea><script>alert('BIM');</script>`;
		assert.equal(a.value, expected);
		assert.equal(b.value, expected);
		assert.equal(root.querySelectorAll('script').length, 0);
	}
});
