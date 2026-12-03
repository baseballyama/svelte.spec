import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'batch.flushsync.nested', 'batch.flushsync.applies'],
	description: 'A pre effect that invalidates itself keeps running until it settles when a user effect calls flushSync() during the flush (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	isolate: true,
	modes: ['client', 'hydrate'],
	html: '<p>3</p><button>set</button>',
	test({ target, assert, flushSync }) {
		// a later write is flushed normally
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '10');
	}
});
