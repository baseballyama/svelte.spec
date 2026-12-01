import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.initial-undefined'],
	description: 'When the bound value is undefined at mount, the binding takes the value of the initially selected option',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [s1, s2] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(s1.selectedIndex, 0);
		assert.equal(s2.selectedIndex, 1);
		assert.equal(output.textContent, 'x y');
	}
});
