import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field"],
	description: "$derived and $derived.by class fields, including private fields and constructor assignments, are reactive per instance",
	kind: 'runtime',
	html: '<button>inc</button><output>2 3 101 2 201</output>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '4 6 102 2 201');
	}
});
