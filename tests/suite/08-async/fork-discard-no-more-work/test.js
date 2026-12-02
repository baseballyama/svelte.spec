import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.discard'],
	description: 'After a fork whose work is still pending is discarded, a later update does not evaluate expressions in the view of the fork, and is committed without it (client only: fork is unavailable on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [fork, discard, update, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<p>0/0</p>');
		assert.deepEqual(logs.splice(0), ['0/0']);

		fork.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0/0</p>');
		assert.deepEqual(logs.splice(0), ['1/0']);

		discard.click();
		await tick();
		update.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0/0</p>');
		assert.deepEqual(logs.splice(0), ['0/1']);

		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<p>0/1</p>');
		assert.deepEqual(logs, []);
	}
});
