import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.unsafe-mutation"],
	description: "Spring.prototype.set on a Spring created outside a derived, called while the derived is evaluated, throws state_unsafe_mutation",
	modes: ["client","hydrate"],
	runtimeError: "state_unsafe_mutation",
	html: "<button>go</button><p>none</p>",
	kind: "runtime",
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	},
});
