import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.rerun', 'reactivity.abort.disconnect', 'reactivity.error.derived-boundary'],
	description: 'A derived that throws when it runs again makes the error boundary destroy the effect that reads it while it is running: the signal of the previous run aborts before the new run, and the signal of the run in progress aborts when the derived disconnects (ported from the svelte sample abort-signal-derived-disconnected-while-running)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>0</p>');
		assert.deepEqual(logs.splice(0), ['run 0']);
		flushSync(() => target.querySelector('button').click());
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>failed</p>');
		assert.deepEqual(logs, ['aborted 0', 'run 1', 'aborted 1']);
	}
});
