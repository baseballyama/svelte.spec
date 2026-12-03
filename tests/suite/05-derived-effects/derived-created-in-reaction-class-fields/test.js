import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.deps.created-in-reaction', 'derived.class-field'],
	description: 'Without experimental.async, state and derived fields of an instance constructed inside an effect or inside a derived, and read by its constructor, are not dependencies of that effect or derived: writing them neither re-runs the effect nor re-evaluates the derived, while the template that reads the fields updates (svelte sample untrack-own-deriveds). Effects only run on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		const [button] = target.querySelectorAll('button');
		flushSync(() => button.click());
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>1/2</p><p>1/2</p>');
		assert.deepEqual(logs, [[0, 0], [0, 0]]);
	}
});
