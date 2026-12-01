import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.autofocus"],
	description: "An autofocus element is focused after mounting",
	kind: "runtime",
	modes: ["client"],
	test: async ({ target, assert, tick }) => {
		const input = target.querySelector('input');
		await Promise.resolve();
		assert.equal(input.autofocus, true);
		assert.equal(document.activeElement, input);
		input.blur();
	}
});
