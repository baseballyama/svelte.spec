import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-boundary'],
	description: 'An exception thrown by a $effect.pre when it re-runs is passed to the nearest error boundary, which shows its failed snippet',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['onerror pre failed']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>inc</button>');
	}
});
