import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.no-proxy","derived.unsafe-mutation.exceptions"],
	description: "A derived that writes, inside untrack, a property of a state proxy and returns that proxy: mutating the returned proxy is reactive, and a change of the derived's dependency resets the property (ported from runtime-runes/derived-unowned-12)",
	kind: 'runtime',
	modes: ["client","server","hydrate"],
	test({ assert, target, logs, flushSync, raf }) {
		const [btn1, btn2] = target.querySelectorAll('button');
		btn1.click();
		flushSync();
		btn2.click();
		flushSync();
		btn1.click();
		flushSync();
		btn1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>linked.current</button> 3 <button>count</button> 1');
	}
});
