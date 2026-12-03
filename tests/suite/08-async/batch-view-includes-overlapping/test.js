import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.batch.merge', 'async.batch.supersede'],
	description: 'A batch that writes a source written by an earlier pending batch evaluates its async expressions in a view that includes the other writes of the earlier batch, and is committed together with it (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [first, second, q3, q2] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.deepEqual(logs.splice(0), ['q(0)']);

		first.click();
		await tick();
		second.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['q(2)', 'q(3)']);
		assert.htmlEqual(p.innerHTML, '0 0 0');

		q3.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 1 3');

		q2.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '2 1 3');
		assert.deepEqual(logs, []);
	}
});
