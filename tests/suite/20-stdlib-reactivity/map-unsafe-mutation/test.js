import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation","lib.reactivity.map.getorinsertcomputed"],
	description: "Mutating a SvelteMap created outside a derived throws state_unsafe_mutation while the derived is evaluated in a runes component, even for no-op writes; getOrInsertComputed throws before calling its callback; untrack allows it (client only: the server variant has no reactions, so nothing is unsafe there)",
	kind: "runtime",
	modes: ["client"],

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, "unsafe unsafe unsafe unsafe unsafe [[\"a\",1]] ok 3 unsafe 0 false");
	}
});
