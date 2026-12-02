import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.module","derived.class-field","derived.equality"],
	description: "A derived field of an instance created in the module script, read by effects of the component, notifies them only when its value changes (ported from runtime-runes/class-state-derived-unowned and class-state-constructor-derived-unowned)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const btn = target.querySelector('button');
		for (let i = 0; i < 4; i++) {
			btn.click();
			flushSync();
		}
		assert.deepEqual(logs, [0, 'class false', 'local false', 1, 2, 3, 4, 'class true', 'local true']);
	}
});
