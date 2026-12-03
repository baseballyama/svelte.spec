import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pending'],
	description: '$effect.pending() is 0 in an effect root created outside any component, where no boundary encloses the current effect. Module test, client only: on the server the function of $effect.root is not called',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, module, logs, flushSync }) {
		const stop = module.go();
		flushSync();
		stop();
		assert.deepEqual(logs, ['root 0', 'effect 0']);
	}
});
