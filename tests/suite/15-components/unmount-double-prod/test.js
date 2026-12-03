import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.unmount.not-mounted', 'component.unmount.promise'],
	description: 'In production mode, unmounting a component a second time does nothing, emits no warning and returns an already resolved promise (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: false },
	html: '<button>go</button><div></div>',

	async test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		assert.deepEqual(logs, [true, 'resolved', 'microtask']);
		assert.htmlEqual(target.innerHTML, '<button>go</button><div></div>');
	}
});
