import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pre.immediate","effect.root"],
	description: "A $effect.pre created inside an effect root created by an event handler runs synchronously, before the root function returns, and re-runs at later flushes until the root is destroyed",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [create, inc, stop] = target.querySelectorAll('button');
		create.click();
		assert.deepEqual(logs, ['root start', 'pre 0', 'root end', 'after']);
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['root start', 'pre 0', 'root end', 'after', 'pre 1']);
		stop.click();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['root start', 'pre 0', 'root end', 'after', 'pre 1']);
	}
});
