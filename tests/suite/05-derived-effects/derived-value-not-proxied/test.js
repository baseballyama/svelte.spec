import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.no-proxy"],
	description: "The value of a derived is not made deeply reactive: mutating a plain object returned by a derived does not update dependents",
	kind: 'runtime',
	html: '<button>mutate</button><button>inc</button><output>1</output>',
	test({ assert, target, flushSync }) {
		const [mutate, inc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		mutate.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '1');
		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '2');
	}
});
