import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.form-reset.pending-flush'],
	description: 'When state is assigned and the form is reset in the same task, the flush of the assignment comes first: the reset handlers read the option value and the default value of the updated DOM',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, tick, instance }) {
		const [form] = target.querySelectorAll('form');
		assert.deepEqual(instance.get(), ['a', 't']);
		instance.assign_and_reset(form);
		await tick();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(instance.get(), ['b', 'u!']);
	}
});
