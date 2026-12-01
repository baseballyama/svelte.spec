import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.windows-1252"],
	description: "References in 128-159 map through windows-1252",
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "€|™|–|");
	},
	testServer: ({ html, assert }) => {
		assert.ok(html.includes("€|™|–|"));
	}
});
