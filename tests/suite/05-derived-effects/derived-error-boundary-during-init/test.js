import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.error.boundary', 'derived.error'],
	description: 'Inside an error boundary, a derived that throws when read during the initialization of the component that owns it (its owner has not completed its first run) makes the read throw; the boundary is not triggered',
	kind: 'runtime',
	html: '<p>inner</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['init caught boom']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['init caught boom']);
	}
});
