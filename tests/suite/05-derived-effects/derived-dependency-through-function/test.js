import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.sync"],
	description: "Values read synchronously by functions called from a derived expression are dependencies",
	kind: 'runtime',
	html: '<button>inc</button><output>10</output>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '20');
	}
});
