import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation.exceptions"],
	description: "Writing to state created during the evaluation of the derived, or inside untrack, does not throw",
	kind: 'runtime',
	html: '<button>inc</button><output>2</output>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '4');
	}
});
