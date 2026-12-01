import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.reason'],
	description: 'The signal returned by getAbortSignal() in an async expression is aborted, with an Error as reason, when the expression is evaluated again (client only: the server does not re-evaluate expressions)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [increment, pop] = target.querySelectorAll('button');
		assert.deepEqual(logs, []);

		increment.click();
		flushSync();
		assert.deepEqual(logs, ['aborted 0 true']);

		increment.click();
		flushSync();
		assert.deepEqual(logs, ['aborted 0 true', 'aborted 1 true']);

		pop.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2');
	}
});
