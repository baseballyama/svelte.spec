import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.dynamic"],
	description: "The dependencies of a derived are the values read by its most recent evaluation",
	kind: 'runtime',
	html: '<button>flag</button><button>a</button><button>b</button><output>1</output>',
	test({ assert, target, flushSync, logs }) {
		const [bf, ba, bb] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		logs.length = 0;
		bb.click();
		flushSync();
		assert.deepEqual(logs, []);
		ba.click();
		flushSync();
		assert.deepEqual(logs, ['compute']);
		assert.htmlEqual(output.innerHTML, '2');
		bf.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '3');
		logs.length = 0;
		ba.click();
		flushSync();
		assert.deepEqual(logs, []);
		bb.click();
		flushSync();
		assert.deepEqual(logs, ['compute']);
		assert.htmlEqual(output.innerHTML, '4');
	}
});
