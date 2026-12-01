import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.order.block-before-pre'],
	description: 'In async mode, when an update runs, block effects (such as an if block choosing a branch) run before $effect.pre effects of the same component (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	test({ assert, target, flushSync, logs }) {
		assert.deepEqual(logs, ['pre 0', 'even 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['pre 0', 'even 0', 'odd 1', 'pre 1']);
	}
});
