import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.customizable-select.rich"],
	description: "Rich option content is rendered when supported, otherwise its text",
	kind: "runtime",
	modes: ["client"],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('option').textContent, 'bold text');
	}
});
