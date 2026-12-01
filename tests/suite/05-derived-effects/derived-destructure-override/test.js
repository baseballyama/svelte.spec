import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure.override"],
	description: "A binding introduced by a destructuring $derived declared with let can be assigned independently of the others",
	kind: 'runtime',
	html: '<button>assign</button><button>inc</button><output>1 10</output>',
	test({ assert, target, flushSync }) {
		const [assign, inc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assign.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '99 10');
		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '2 20');
	}
});
