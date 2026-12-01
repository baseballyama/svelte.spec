import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.snapshot.no-tojson'],
	description: 'The $inspect snapshot does not call toJSON and copies an object passed twice once (no server mode: server values are not snapshotted)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '',

	test({ assert, logs }) {
		assert.deepEqual(logs, [[true, false, 'object', 1, 'y,toJSON']]);
	}
});
