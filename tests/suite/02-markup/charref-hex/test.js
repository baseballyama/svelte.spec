import { defineTest } from '#harness';

const expected = "A|B|😀|&#xzz";

export default defineTest({
	spec: ["text.charref.hex"],
	description: "Hexadecimal references are decoded with `x` or `X`, with or without `;`; `&#x` followed by no hexadecimal digit stays literal, on the client and in server output",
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
