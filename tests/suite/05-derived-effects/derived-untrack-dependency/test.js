import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.deps.untrack"],
	description: "Values read inside untrack are not dependencies of a derived",
	kind: 'runtime',
	html: '<button>a</button><button>b</button><output>11</output>',
	test({ assert, target, flushSync }) {
		const [ba, bb] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		bb.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '11');
		ba.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '13');
	}
});
