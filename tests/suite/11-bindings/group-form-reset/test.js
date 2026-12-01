import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.form-reset'],
	description: 'A form reset writes null to a radio group binding and an empty array to a checkbox group binding',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [form] = target.querySelectorAll('form');
		const [output] = target.querySelectorAll('output');
		form.reset();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.equal(output.textContent, 'null []');
	}
});
