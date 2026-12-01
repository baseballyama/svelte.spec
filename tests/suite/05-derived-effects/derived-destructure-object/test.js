import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.destructure"],
	description: "Every binding introduced by a destructuring $derived declaration is reactive",
	kind: 'runtime',
	html: '<button>inc</button><output>1 2 default {"e":3}</output>',
	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '2 4 default {"e":6}');
	}
});
