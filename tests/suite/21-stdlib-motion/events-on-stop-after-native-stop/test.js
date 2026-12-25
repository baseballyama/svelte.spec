import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.events.on.stop'],
	description: 'When a native listener of the ancestor stopped propagation before the listener added with on runs, a delegated handler of a descendant that stops propagation too does not keep that listener from being called; listeners further out are not called',
	html: '<main><div><button>b</button></div></main>',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['native', 'button', 'on div']);
	}
});
