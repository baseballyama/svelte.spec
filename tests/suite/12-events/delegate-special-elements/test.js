import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.special.after-delegated', 'event.delegate.stop', 'event.delegate.managed-boundary'],
	description:
		'Bubble-phase event attributes of svelte:body, svelte:document and svelte:window run after the delegated handlers of the dispatch, in path order; a delegated stopPropagation prevents them',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['button', 'div', 'body', 'document', 'window']);
		logs.length = 0;
		target.querySelector('p').click();
		assert.deepEqual(logs, ['p stop']);
	}
});
