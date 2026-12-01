import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.throws'],
	description: 'If the function passed to fork() throws, the fork is discarded and the exception propagates to the caller of fork() (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [go, add] = target.querySelectorAll('button');
		go.click();
		await tick();
		assert.deepEqual(logs, ['oops']);
		assert.htmlEqual(target.querySelector('p').innerHTML, '0');

		add.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '10');
	}
});
