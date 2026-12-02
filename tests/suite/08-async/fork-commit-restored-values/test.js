import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.commit', 'async.fork.reverted'],
	description: 'A fork that writes a state and a writable derived and then writes their original values back changes nothing when committed (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		const [create, commit] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		create.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0:0');

		commit.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '0:0');
	}
});
