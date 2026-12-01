import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.hex"],
	description: "Hexadecimal references are decoded with `x` or `X`, with or without `;`",
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "A|B|😀|&#xzz");
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes("A|B|😀|"));
	}
});
