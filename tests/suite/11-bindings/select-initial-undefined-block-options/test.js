import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.initial-undefined'],
	description: 'When the bound value is undefined at mount, the binding takes the value of the option that the host has selected: any option when a block inserts one of them, and the first option that is not disabled when all are static',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [first, enabled] = target.querySelectorAll('select');
		const [o1, o2] = target.querySelectorAll('output');
		assert.ok(first.selectedIndex >= 0);
		assert.equal(o1.textContent, first.value);
		assert.equal(enabled.selectedIndex, 1);
		assert.equal(o2.textContent, 'd');
	}
});
