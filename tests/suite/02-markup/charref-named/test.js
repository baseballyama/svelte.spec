import { defineTest } from '#harness';

const expected = "&|<|>|\"| |©|♥|∳";

export default defineTest({
	spec: ["text.charref.named"],
	description: "Named character references are decoded in text",
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(/** @type {HTMLElement} */ (target.querySelector('p')).textContent, expected);
	},
	testServer: ({ html, assert }) => {
		// the output is parsed, so any escaping that parses to the same text is accepted
		const root = document.createElement('div');
		root.innerHTML = html;
		assert.equal(/** @type {HTMLElement} */ (root.querySelector('p')).textContent, expected);
	}
});
