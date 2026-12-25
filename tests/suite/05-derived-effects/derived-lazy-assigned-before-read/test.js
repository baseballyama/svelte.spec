import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy', 'derived.override.reset'],
	description: 'An assignment evaluates a derived that was never read; a derived that is neither read nor assigned is never evaluated (client only: on the server an assignment evaluates nothing)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ module, assert }) {
		assert.deepEqual(module.run(), ['assigned 2', 10]);
	}
});
