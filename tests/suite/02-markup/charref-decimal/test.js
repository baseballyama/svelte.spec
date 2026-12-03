import { defineTest } from '#harness';

const expected = "A|B|😀|A";

export default defineTest({
	spec: ["text.charref.decimal"],
	description: "Decimal references are decoded with or without `;`",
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
