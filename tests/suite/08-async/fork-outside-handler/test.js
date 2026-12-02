import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.speculative', 'async.fork.reverted', 'async.fork.commit-promise'],
	description: 'fork() can be called outside any event handler or effect (here, from the test after mount); commit() applies the change and resolves after the DOM is updated (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, instance }) {
		await tick();
		const { fork } = await import('svelte');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '0 0');

		const f = fork(() => {
			instance.set(5);
		});
		await tick();
		assert.htmlEqual(p.innerHTML, '0 0');
		assert.equal(instance.get(), 0);

		await f.commit();
		assert.htmlEqual(p.innerHTML, '5 10');
		assert.equal(instance.get(), 5);
	}
});
