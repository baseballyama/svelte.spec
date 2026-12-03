import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.unsafe-mutation"],
	description: "Development mode: set on a Spring or a Tween created during the evaluation of the derived does not throw (ported from runtime-runes/side-effect-derived-spring and -tween)",
	compileOptions: { dev: true },
	html: "<button>external</button><button>internal</button>",
	kind: "runtime",
	test({ target, assert, flushSync }) {
		const [, internal] = target.querySelectorAll('button');
		internal.click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '1 2');
	},
});
