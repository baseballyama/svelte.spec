import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.named-without-semicolon"],
	description: "Legacy names without `;` are decoded in text, even before alphanumerics",
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "&|&x|©2|¬it;");
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes("©2|¬it;"));
	}
});
