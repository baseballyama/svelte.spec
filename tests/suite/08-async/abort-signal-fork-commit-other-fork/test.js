import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.effect', 'async.abort.fork-commit'],
	description: 'Two open forks have evaluated a synchronous derived; when one of them is committed, the signal of the evaluation in the real world is aborted, not that of the evaluation of the committed fork (client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [fork, commit] = target.querySelectorAll('button');
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');

		fork.click();
		await tick();
		assert.deepEqual(logs, []);

		commit.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
		assert.ok(logs.includes('abort 0'), 'the replaced evaluation is aborted');
		assert.ok(!logs.includes('abort 2'), 'the evaluation that became the committed one is not aborted');
	}
});
