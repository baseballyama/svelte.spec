import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.unsafe-mutation"],
	description: "Development mode: set on a Spring created outside a derived, called while the derived is evaluated, throws state_unsafe_mutation (ported from runtime-runes/side-effect-derived-spring)",
	compileOptions: { dev: true },
	modes: ["client","hydrate"],
	runtimeError: "state_unsafe_mutation",
	html: "<button>external</button><button>internal</button>",
	kind: "runtime",
	test({ target, flushSync }) {
		const [external] = target.querySelectorAll('button');
		external.click();
		flushSync();
	},
});
