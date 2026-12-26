import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update'],
	description:
		'An exception thrown by an update of a pending snippet is handled by the next enclosing boundary, not by the boundary of the snippet. Only in client mode: the update needs a pending boundary',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	props: { promise: () => new Promise(() => {}) },
	test({ target, assert, flushSync, logs }) {
		assert.htmlEqual(target.innerHTML, '<button>fail</button><i>waiting</i>');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['outer expected']);
		assert.htmlEqual(target.innerHTML, '<button>fail</button><b>outer</b>');
	}
});
