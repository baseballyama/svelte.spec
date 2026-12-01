import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.legacy-only'],
	description: 'beforeUpdate called (from a helper module) during the initialization of a runes mode component throws lifecycle_legacy_only (client); the server versions do nothing',
	kind: 'runtime',
	runtimeError: { client: 'lifecycle_legacy_only', hydrate: 'lifecycle_legacy_only' },
	ssrHtml: '<p>0</p>'
});
