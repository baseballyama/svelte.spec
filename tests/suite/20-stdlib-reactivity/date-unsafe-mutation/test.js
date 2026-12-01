import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "A writing method of a SvelteDate created outside a derived throws state_unsafe_mutation inside it and leaves the date unchanged (client only: the server variant has no reactions, so nothing is unsafe there)",
	kind: "runtime",
	modes: ["client"],

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, "unsafe unsafe 0");
	}
});
