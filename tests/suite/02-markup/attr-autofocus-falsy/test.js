import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.autofocus'],
	description: 'An autofocus attribute whose value is falsy does not focus the element, on the client and after hydration (focus is not part of the server output)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: async ({ target, assert }) => {
		await Promise.resolve();
		await Promise.resolve();
		const inputs = target.querySelectorAll('input');
		assert.equal(inputs[0].autofocus, false);
		assert.equal(inputs[1].autofocus, false);
		assert.notEqual(document.activeElement, inputs[0]);
		assert.notEqual(document.activeElement, inputs[1]);
		assert.equal(document.activeElement, document.body);
	}
});
