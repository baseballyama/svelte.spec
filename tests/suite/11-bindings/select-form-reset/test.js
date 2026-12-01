import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.default-value', 'bind.select.form-reset'],
	description: 'A non-nullish bound value takes precedence over defaultValue at mount; a nullish one yields to it; a form reset writes the value of the default option back',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [s1, s2] = target.querySelectorAll('select');
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');
		assert.equal(s1.value, 'x');
		assert.equal(s2.value, 'z');
		assert.equal(output.textContent, 'x z');

		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, 'y z');
		assert.equal(s1.value, 'y');
	}
});
