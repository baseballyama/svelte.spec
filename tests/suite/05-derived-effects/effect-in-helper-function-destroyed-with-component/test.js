import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.class","effect.teardown.destroy"],
	description: "An effect created by a function of a Svelte module called during the initialization of a component belongs to that component: it re-runs with its dependencies and is destroyed with the component",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [toggle, inc] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		toggle.click();
		flushSync();
		assert.deepEqual(logs, [['run', 0], ['teardown', 0], ['run', 1], ['teardown', 1]]);
		toggle.click();
		flushSync();
		assert.deepEqual(logs, [['run', 0], ['teardown', 0], ['run', 1], ['teardown', 1], ['run', 0]]);
	}
});
