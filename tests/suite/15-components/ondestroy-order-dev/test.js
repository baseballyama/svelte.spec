import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.ondestroy', 'lifecycle.ondestroy.order'],
	description: 'onDestroy callbacks run when the component is destroyed: descendants before ancestors, siblings in order, and within a component in registration order with onMount cleanups, in development mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>hide</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			'inner-1 mount cleanup',
			'inner-1 destroy',
			'inner-2 mount cleanup',
			'inner-2 destroy',
			'outer mount cleanup',
			'outer destroy'
		]);
	}
});
