import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.override","derived.override.reset"],
	description: "Assigning to a let derived sets its value until one of its dependencies changes",
	kind: 'runtime',
	html: '<button>optimistic</button><button>server</button><output>1</output>',
	test({ assert, target, flushSync }) {
		const [optimistic, server] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		optimistic.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '11');
		optimistic.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '21');
		server.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '2');
	}
});
