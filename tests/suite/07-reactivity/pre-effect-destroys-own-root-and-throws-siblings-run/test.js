import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-destroyed', 'reactivity.inv.no-lost-updates'],
	description: 'The exception of a pre effect that has destroyed the effect root that contains it is discarded, and the flush continues with the effects after that root (client and hydrate: effects do not run again on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['user 1']);
	}
});
