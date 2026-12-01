import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.unsafe-mutation"],
	description: "Writing methods of a SvelteURLSearchParams created outside a derived throw state_unsafe_mutation inside it (client only: the server variant has no reactions, so nothing is unsafe there)",
	kind: "runtime",
	modes: ["client"],

	test({ target, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, "unsafe unsafe unsafe unsafe a=1");
	}
});
