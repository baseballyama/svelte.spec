import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.pending', 'effect.pending.outside'],
	description: '$effect.pending() is 0 in a derived that was created where there is no current effect; the same call outside an effect and a derived throws. Module test, client only: on the server the function of $effect.root is not called',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, module, logs, flushSync }) {
		const stop = module.go();
		flushSync();
		stop();
		assert.deepEqual(logs, [0, 'by 0', 'effect by 0']);
		assert.throws(() => module.outside());
	}
});
