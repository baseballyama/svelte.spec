import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.no-proxy"],
	description: "A derived whose value is part of a deeply reactive $state object can be used to mutate that object",
	kind: 'runtime',
	html: '<button>mutate</button><button>next</button><output>a,b</output>',
	test({ assert, target, flushSync }) {
		const [mutate, next] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		mutate.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'a!,b');
		next.click();
		mutate.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'a!,b!');
	}
});
