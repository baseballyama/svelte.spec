import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit-superseded', 'async.fork.commit-order'],
	description: 'When every write of a fork has been overwritten by a batch committed after the fork was created, commit() applies nothing and its promise resolves (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		const [fork1, fork2, update, commit] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		fork1.click();
		await tick();
		fork2.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0');

		update.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '3');

		commit.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, '3');
		assert.deepEqual(logs, ['f1 resolved', 'f2 resolved']);
	}
});
