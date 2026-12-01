import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.create-class-component'],
	description: 'createClassComponent mounts a component with Svelte 4 constructor options and returns an instance with $set and $destroy; the initial render is synchronous, $set is applied at the next flush',
	kind: 'runtime',
	modes: ['client'],
	test({ assert, logs }) {
		assert.deepEqual(logs, ['1', '1', '2', '""']);
	}
});
