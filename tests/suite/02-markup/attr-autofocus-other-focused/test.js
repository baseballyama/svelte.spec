import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.autofocus'],
	description: 'An autofocus element is not focused when another element already has focus when the focus would happen (here a button focused by an attachment during mounting), on the client and after hydration',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: async ({ target, assert }) => {
		await Promise.resolve();
		await Promise.resolve();
		const button = /** @type {HTMLButtonElement} */ (target.querySelector('button'));
		assert.equal(document.activeElement, button);
		button.blur();
	}
});
