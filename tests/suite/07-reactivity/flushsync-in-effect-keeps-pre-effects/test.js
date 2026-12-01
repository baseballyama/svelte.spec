import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'batch.flushsync.nested', 'batch.flushsync.applies'],
	description: 'A pre effect that invalidates itself keeps running until it settles when a user effect calls flushSync() during the flush (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>3</p>'
});
