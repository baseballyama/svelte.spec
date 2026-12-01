import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.ondestroy.server'],
	description: 'During server rendering, onDestroy callbacks run after the whole component tree has been rendered, descendants before ancestors and siblings in order; onMount callbacks do not run',
	kind: 'ssr',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['main script', 'inner-1 destroy', 'inner-2 destroy', 'outer destroy', 'sibling destroy', 'main destroy']);
	}
});
