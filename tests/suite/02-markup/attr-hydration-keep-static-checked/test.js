import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-remove-defaults', 'attr.runtime.static'],
	description: 'A checked attribute without a value is static and stays after hydration, so that the default checkedness is that of a client mount (expected failure in hydrate mode)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	async test({ target, assert }) {
		// the removal during hydration may be deferred
		await new Promise((resolve) => setTimeout(resolve, 0));
		const input = target.querySelector('input');
		assert.equal(input.checked, true);
		assert.equal(input.defaultChecked, true);
		input.checked = false;
		target.querySelector('form').reset();
		assert.equal(input.checked, true);
	}
});
