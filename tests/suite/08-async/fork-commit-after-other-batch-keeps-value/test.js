import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.fork.commit-order'],
	description: 'When a fork is committed after another batch changed the same state, a later batch still sees the value of that other batch (expected failure: the view of the later batch goes back to the value from before that batch)',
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

		const first = instance.start_fork({ a: 10 });
		await wait();
		await settle(10);
		const second = instance.start_fork({ a: 20 });
		await wait();

		first.commit();
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>10 0 10</p>');

		// load(20) is still pending
		second.commit();
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>10 0 10</p>');

		instance.calls.length = 0;
		await set({ b: 1 });
		assert.ok(!instance.calls.includes(1), 'b = 1 is evaluated with the value of a from before both forks');
		assert.ok(instance.calls.includes(11));

		await settle(11);
		assert.htmlEqual(target.innerHTML, '<p>10 1 11</p>');
	}
});
