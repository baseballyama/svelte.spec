import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.tracking"],
	description: "$effect.tracking() is false in a transition function and in the setter called by a binding (ported from runtime-runes/effect-tracking-transition and effect-tracking-binding-set)",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync, window }) {
		const button = target.querySelector('button');
		const input = target.querySelector('input');
		button.click();
		flushSync();
		button.click();
		flushSync();
		input.value = 'x';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.deepEqual(logs, [['transition', false], ['transition', false], ['setter', false]]);
	}
});
