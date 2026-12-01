import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.named"],
	description: "Named character references are decoded in text",
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "&|<|>|\"| |©|♥|∳");
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes(" |©|♥|∳"));
	}
});
