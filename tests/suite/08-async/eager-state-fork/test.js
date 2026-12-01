import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.eager.fork'],
	description: '$state.eager does not show the changes of a fork until it is committed (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [fork, commit] = target.querySelectorAll('button');
		fork.click();
		await tick();
		assert.equal(target.querySelector('p').innerHTML, '0');

		commit.click();
		await tick();
		assert.equal(target.querySelector('p').innerHTML, '1');
	}
});
