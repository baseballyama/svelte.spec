import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.autofocus'],
	description: 'An autofocus property of a spread attribute whose value is truthy focuses the element after mounting, on the client and after hydration (focus is not part of the server output)',
	kind: 'runtime',
	test: async ({ target, assert }) => {
		await Promise.resolve();
		const input = /** @type {HTMLInputElement} */ (target.querySelector('input'));
		assert.equal(input.autofocus, true);
		assert.equal(document.activeElement, input);
		input.blur();
	}
});
