import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount.not-mounted'],
	description: 'Unmounting a component a second time does nothing, returns a promise, and emits lifecycle_double_unmount in development mode (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['lifecycle_double_unmount'],
	html: '<button>go</button><div></div>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [true]);
		assert.htmlEqual(target.innerHTML, '<button>go</button><div></div>');
	}
});
