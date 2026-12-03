import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.checked.nullish', 'bind.checked.initial'],
	description: 'A nullish bound value takes the checked property, which is true when defaultChecked is set; a non-nullish bound value overrides defaultChecked (no server mode: the server output for this case is covered by checked-default-checked-server, an expected failure)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [a, b, c] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([a.checked, b.checked, c.checked], [true, true, false]);
		assert.equal(output.textContent, 'true true false');
	}
});
