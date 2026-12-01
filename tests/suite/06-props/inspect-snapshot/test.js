import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.snapshot'],
	description: 'The callback receives a deep snapshot of state proxies, not the proxies themselves (no server mode: server state is not proxied)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<p>1</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [[false, false, true]]);
	}
});
