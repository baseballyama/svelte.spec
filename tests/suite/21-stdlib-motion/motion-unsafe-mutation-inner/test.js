import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.motion.unsafe-mutation"],
	description: "set on a Spring or Tween created during the evaluation of a derived does not throw",
	html: "<button>go</button><p>none</p>",
	kind: "runtime",
	modes: undefined,
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1 2');
	},
});
