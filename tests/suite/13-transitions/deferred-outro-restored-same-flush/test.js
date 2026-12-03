import { defineTest } from '#harness';

// adapted from svelte/tests/runtime-runes/samples/deferred-outro-restored (custom deferred function instead of crossfade)
export default defineTest({
	spec: ['transition.fn.deferred', 'transition.outro.resume', 'transition.inout.restart'],
	description: 'When content with a deferred outro is selected again within the same flush, the transition function is called for the outro, and the outro is aborted before its deferred configuration runs, and the content is kept',
	kind: 'runtime',
	html: '<button>go</button><p>deferred outro</p>',

	test({ target, assert, flushSync, raf, logs }) {
		const p = target.querySelector('p');
		target.querySelector('button')?.click();
		flushSync();
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>go</button><p>deferred outro</p>');
		assert.equal(target.querySelector('p'), p);
		assert.deepEqual(logs, ['send']);
	}
});
