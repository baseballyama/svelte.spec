import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-deep"],
	description: "A plain object assigned to a property of a state proxy becomes deeply reactive",
	kind: 'runtime',
	html: '<button>set</button><button>inc</button><p></p>',

	test({ target, assert, flushSync }) {
		const [set, inc] = target.querySelectorAll('button');
		set.click();
		flushSync();
		inc.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
