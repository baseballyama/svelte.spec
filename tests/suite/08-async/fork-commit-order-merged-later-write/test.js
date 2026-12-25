import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit-order'],
	description: 'A fork that is committed does not overwrite a later write of the same state, also when the batch of that write has been merged into an earlier batch that is still pending (expected failure: the value of the fork is shown)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },
	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		const settle = async (value) => {
			instance.settle(value);
			await wait();
		};
		const set = async (values) => {
			instance.set(values);
			await wait();
		};
		await wait();
		await settle(0);
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		await set({ a: 1, b: 1 });
		const fork = instance.start_fork({ b: 2 });
		await wait();

		// overlaps the pending batch and has no async work, so it is merged into it
		await set({ b: 3 });
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		fork.commit();
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>0 0 0</p>');

		await settle(1);
		assert.htmlEqual(target.innerHTML, '<p>1 3 1</p>');
	}
});
