import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.store'],
	description: 'Self-assigning a store subscription after mutating its value sets the store and re-runs the reactive statements that read it (ported from runtime-legacy/instrumentation-auto-subscription-self-assignment)',
	kind: 'runtime',
	html: '<button>go</button><p>[]</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '[42]');
	}
});
