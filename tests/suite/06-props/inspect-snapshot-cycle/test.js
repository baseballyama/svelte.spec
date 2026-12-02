import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.snapshot', 'inspect.with.init'],
	description: 'Values with cycles (a class instance referring to itself, a state proxy whose nested object refers back to it) are passed as copies that preserve the cycles (adapted from runtime-runes/inspect-recursive-2; client and hydrate only: server values are not snapshotted)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ assert, logs }) {
		assert.deepEqual(logs, [['init', true, true, true, true]]);
	}
});
