import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit-superseded', 'async.fork.commit-promise'],
	description: 'A fork whose writes leave the state unchanged can be committed after unrelated updates: the promise resolves and nothing changes (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		const [preload, other, commit] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		preload.click();
		await tick();
		other.click();
		await tick();
		assert.htmlEqual(p.innerHTML, 'true 1');

		commit.click();
		await tick();
		await tick();
		assert.htmlEqual(p.innerHTML, 'true 1');
		assert.deepEqual(logs, ['resolved']);
	}
});
