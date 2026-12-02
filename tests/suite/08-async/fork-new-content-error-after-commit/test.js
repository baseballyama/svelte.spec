import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.speculative', 'async.fork.commit', 'async.error.boundary'],
	description: 'A rejection of an async expression in content created by a fork is not shown while the fork is pending; when the fork is committed, the boundary shows its failed snippet (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		const [fork, commit, forkOther, commitOther] = target.querySelectorAll('button');
		const a = target.querySelector('#a');
		const b = target.querySelector('#b');

		fork.click();
		await tick();
		forkOther.click();
		await tick();
		assert.htmlEqual(a.innerHTML, '');
		assert.htmlEqual(b.innerHTML, '');

		commit.click();
		await tick();
		commitOther.click();
		await tick();
		assert.htmlEqual(a.innerHTML, '<p>failed</p>');
		assert.htmlEqual(b.innerHTML, '<p>failed</p>');
	}
});
