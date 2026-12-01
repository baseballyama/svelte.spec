import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.memo"],
	description: "A derived read several times without a change of its dependencies is evaluated once",
	kind: 'runtime',
	html: '<button>inc</button><output>2 2 2</output>',
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['compute']);
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '4 4 4');
		assert.deepEqual(logs, ['compute', 'compute']);
	}
});
