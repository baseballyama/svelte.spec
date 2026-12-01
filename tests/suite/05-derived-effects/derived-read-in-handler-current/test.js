import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.read.current"],
	description: "Reading a derived after writing one of its dependencies returns the new value before any flush",
	kind: 'runtime',
	html: '<button>go</button><output>2</output>',
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [14]);
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '2');
		flushSync();
		assert.htmlEqual(output.innerHTML, '14');
	}
});
