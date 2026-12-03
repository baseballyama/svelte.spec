import { defineTest } from '#harness';

export default defineTest({
spec: ['source.structure.nested-script', 'source.structure.nested-style'],
	description: 'Script and style elements that are not at the top level are rendered as elements with their raw text content',
	kind: 'runtime',
	html: '<div><style>div { color: red; }</style> <script>`<>`</script></div>',

	test({ target, assert }) {
		const div = target.querySelector('div');
		assert.equal(div.querySelector('style').textContent, 'div { color: red; }');
		assert.equal(div.querySelector('script').textContent, '`<>`');
	}
});
