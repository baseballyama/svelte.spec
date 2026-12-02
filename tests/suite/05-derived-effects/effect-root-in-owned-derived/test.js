import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.in-derived"],
	description: "An effect root created by a derived that has an owner (here the template) is not destroyed when the derived is re-evaluated; only its destroy function destroys it",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [inc, stop] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.deepEqual(logs, [['root effect', 0], ['root effect', 1]]);
		stop.click();
		assert.deepEqual(logs, [['root effect', 0], ['root effect', 1], ['root teardown', 0], ['root teardown', 1]]);
	}
});
