import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.remove-content'],
	description: 'After a boundary handled an exception thrown by the pending branch of an await block, settling the promise does not render another branch (client only: the server has no transformError)',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, tick, instance, assert }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: pending</p>');
		instance.settle();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: pending</p>');
	}
});
