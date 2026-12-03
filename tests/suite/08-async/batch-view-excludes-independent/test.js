import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.view', 'async.batch.independent', 'async.batch.rebase'],
	description: 'A batch that writes no source written by an earlier pending batch evaluates its async expressions without the writes of that batch and is committed first; the earlier batch then evaluates the expression again in its new view and waits for that run (client only: updates do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [first, second, q5, q1, q6] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.deepEqual(logs.splice(0), ['q(0)']);

		first.click();
		await tick();
		second.click();
		await tick();
		assert.deepEqual(logs.splice(0), ['q(1)', 'q(5)']);

		q5.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 5 5');
		assert.deepEqual(logs.splice(0), ['q(6)']);

		q1.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '0 5 5');

		q6.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '1 5 6');
		assert.deepEqual(logs, []);
	}
});
