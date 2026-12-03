import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.memo","derived.module"],
	description: "A derived declared in the module script of a component, read by an if branch that is destroyed and re-created, is not re-evaluated when it is read again and none of its dependencies changed. Client only: the derived is module-level state shared between the modes of the test, so it would already be evaluated in the hydrate mode (ported from runtime-runes/derived-unowned-8)",
	kind: 'runtime',
	modes: ["client"],
	test({ assert, target, logs, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		btn.click();
		flushSync();
		btn.click();
		flushSync();
		assert.deepEqual(logs, ['recalculating']);
	}
});
