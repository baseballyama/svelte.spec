import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.customizable-select.rich"],
	description: "Rich option content is created as DOM elements even on a host whose HTML parser drops them (jsdom); hydration recreates it",
	kind: "runtime",
	modes: ["client", "hydrate"],
	test: ({ target, assert }) => {
		const option = target.querySelector('option');
		assert.equal(option.querySelector('b')?.textContent, 'bold');
		assert.equal(option.textContent, 'bold text');
	}
});
