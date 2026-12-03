import { defineTest } from '#harness';

const expected = "€|™|–|";

export default defineTest({
	spec: ["text.charref.windows-1252"],
	description: "References in 128-159 map through windows-1252",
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
