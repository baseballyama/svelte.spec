import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.boolean', 'attr.runtime.update'],
	description: 'indeterminate is applied through the indeterminate property of the element (client only: the property has no content attribute, so server rendering has nothing to transfer)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },
	test: ({ target, assert, flushSync }) => {
		const input = /** @type {HTMLInputElement} */ (target.querySelector('input'));
		assert.equal(input.indeterminate, true);
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(input.indeterminate, false);
	}
});
