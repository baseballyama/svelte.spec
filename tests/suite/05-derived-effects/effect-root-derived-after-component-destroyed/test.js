import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.root.independent","derived.inert"],
	description: "A derived created inside an effect root keeps being evaluated after the component that created the root is destroyed, without derived_inert (ported from runtime-runes/effect-root-6)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const [hide, increment] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		increment.click();
		assert.deepEqual(logs, [['count', 1, 'double', 2]]);
	}
});
