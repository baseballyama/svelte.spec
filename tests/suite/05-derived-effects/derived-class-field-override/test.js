import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.class-field.override"],
	description: "Assigning to a derived class field overrides its value until a dependency changes",
	kind: 'runtime',
	html: '<button>assign</button><button>inc</button><output>2</output>',
	test({ assert, target, flushSync }) {
		const [assign, inc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assign.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '50');
		inc.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '4');
	}
});
