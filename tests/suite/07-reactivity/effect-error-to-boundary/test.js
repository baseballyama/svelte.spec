import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-boundary', 'reactivity.inv.error-containment'],
	description: 'An exception thrown by an effect is passed to the nearest error boundary that contains the effect',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['onerror effect failed']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>inc</button>');
	}
});
