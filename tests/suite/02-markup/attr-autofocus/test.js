import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.autofocus"],
	description: "An autofocus element is focused after mounting and after hydration (server mode checks nothing: focus is not part of the server output)",
	kind: "runtime",
	test: async ({ target, assert, tick }) => {
		const input = target.querySelector('input');
		await Promise.resolve();
		assert.equal(input.autofocus, true);
		assert.equal(document.activeElement, input);
		input.blur();
	}
});
