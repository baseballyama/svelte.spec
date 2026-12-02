import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.nullish', 'store.sub.initial-sync-values'],
	description: 'Store subscriptions read in a derived, including ones whose store is undefined or null, evaluate without error',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<h1>store undefined undefined</h1>'
});
