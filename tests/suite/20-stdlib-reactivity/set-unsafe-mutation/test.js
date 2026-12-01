import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "add, delete and clear of a SvelteSet created outside a derived throw state_unsafe_mutation inside it, even when they would not change the set (client only: the server variant has no reactions, so nothing is unsafe there)",
	kind: "runtime",
	modes: ["client"],

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, "unsafe unsafe unsafe ok unsafe [1]");
	}
});
