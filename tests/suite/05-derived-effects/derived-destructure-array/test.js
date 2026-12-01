import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "Array destructuring of $derived.by produces reactive bindings, consuming the iterable once per evaluation",
	kind: 'runtime',
	html: '<button>inc</button><output>1 2 3-4</output>',
	test({ assert, target, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '2 4 6-8');
		assert.deepEqual(logs, ['compute']);
	}
});
