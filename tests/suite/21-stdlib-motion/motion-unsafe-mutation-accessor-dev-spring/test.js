import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.unsafe-mutation.accessors"],
	description: "Development mode: assigning `outerSpring.target` of an object created outside a derived, while the derived is evaluated, throws state_unsafe_mutation",
	compileOptions: { dev: true },
	modes: ["client","hydrate"],
	runtimeError: "state_unsafe_mutation",
	html: "<button>go</button><p>none</p>",
	kind: "runtime",
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	},
});
