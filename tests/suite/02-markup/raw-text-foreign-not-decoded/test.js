import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.charref.no-other-decoding', 'markup.raw-text.content'],
	description: 'Character references in the raw text of a style element inside SVG are not decoded',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('style')?.textContent, 'i { --x: "&lt;"; }');
	},
	testServer: ({ html, assert }) => {
		const root = document.createElement('div');
		root.innerHTML = html;
		assert.equal(root.querySelector('style')?.textContent, 'i { --x: "&lt;"; }');
	}
});
