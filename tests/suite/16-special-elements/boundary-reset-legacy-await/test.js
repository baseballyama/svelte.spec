import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset', 'svelte-boundary.onerror-throws'],
	description: 'In legacy mode, an exception thrown by the then branch of an await block reaches the outer boundary through an onerror that rethrows; reset recreates the content with the already settled promise',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	html: '<p>loading</p>',
	async test({ target, tick, flushSync, instance, assert }) {
		instance.settle();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: then</p><button>reset</button>');
		flushSync(() => target.querySelector('button').click());
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>resolved</p>');
	}
});
