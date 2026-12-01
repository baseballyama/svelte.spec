import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.decimal"],
	description: "Decimal references are decoded with or without `;`",
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "A|B|😀|A");
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes("A|B|😀|A"));
	}
});
