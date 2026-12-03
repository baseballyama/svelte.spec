import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.props', 'legacy.props.local-assignment', 'legacy.accessors.svelte-options'],
	description: 'A prop assigned by a reactive statement is recomputed when its dependency changes and can still be overwritten through its accessor (ported from runtime-legacy/reactive-values-overwrite)',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	modes: ['client', 'hydrate'],
	html: '<p>doubled: 3</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [[4, 'doubled: 4'], [3, 'doubled: 3']]);
	}
});
