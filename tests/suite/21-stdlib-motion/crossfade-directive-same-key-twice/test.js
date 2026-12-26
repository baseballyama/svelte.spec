import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.transition.crossfade.counterpart', 'lib.transition.crossfade.fallback', 'lib.transition.crossfade.directive'],
	description: "When two elements are inserted with receive and the key of one element that is removed with send, exactly one of them uses the counterpart configuration and the other the fallback transition (client and hydrate: transitions run on the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick, raf, logs }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		raf.tick(0);
		assert.equal(logs.filter((l) => l.endsWith(' true')).length, 1);
	}
});
