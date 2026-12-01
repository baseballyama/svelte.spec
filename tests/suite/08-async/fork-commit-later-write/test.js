import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit-order'],
	description: 'Committing a fork applies its writes as if they had been made when the fork was created: a later committed write to the same state takes precedence, other writes of the fork are applied (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [fork, set, commit] = target.querySelectorAll('button');
		const p = () => target.querySelector('p').innerHTML;

		fork.click();
		await tick();
		set.click();
		await tick();
		assert.equal(p(), '5 0');

		commit.click();
		await tick();
		assert.equal(p(), '5 1');
		assert.deepEqual(logs, ['committed 5 1']);
	}
});
