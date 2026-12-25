import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.derived-boundary'],
	description: 'While the content of an error boundary is being created, an exception of a derived whose owner effect has completed its first run is thrown to the code that reads the derived, which catches it; the boundary does not handle it (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>child</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['caught oops']);
	}
});
