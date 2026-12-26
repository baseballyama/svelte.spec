import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.creation', 'reactivity.error.effect-no-boundary', 'reactivity.effect.user-after-mount'],
	description: 'A user effect does not run when it is created, so an exception of its first run does not propagate from mount: it propagates out of the flush that runs it; a later write is flushed normally',
	kind: 'runtime',
	isolate: true, // the inner root is never unmounted, so its container gets the delegated listeners of the events of later tests
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync }) {
		const [go, inc] = target.querySelectorAll('button');
		go.click();
		assert.deepEqual(logs, ['mounted', 'flush threw effect failed']);
		// a later write to a source that the failed flush also wrote (this also completes the work of the failed flush)
		inc.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '2');
	}
});
