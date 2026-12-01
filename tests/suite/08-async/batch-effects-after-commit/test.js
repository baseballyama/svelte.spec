import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.effects'],
	description: 'Effects that depend on a change with pending async work do not run until the change is committed',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><button>shift</button><p>0</p>',

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [increment, shift] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['pre 0', 'effect 0']);

		increment.click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['pre 0', 'effect 0']);

		shift.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
		assert.deepEqual(logs, ['pre 0', 'effect 0', 'pre 1', 'effect 1']);
	}
});
