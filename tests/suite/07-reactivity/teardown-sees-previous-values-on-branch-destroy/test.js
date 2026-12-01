import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-previous-values'],
	description: 'Teardowns of effects destroyed by a flush (here an if branch) also see the values from before the batch',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['teardown a']);
	}
});
