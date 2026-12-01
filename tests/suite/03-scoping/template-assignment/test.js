import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.template-runtime","scope.assign.allowed"],
	description: "An assignment in a template expression assigns the binding as an assignment in the script would",
	kind: 'runtime',
	html: "<button>a</button><button>b</button><button>c</button><output>0 0</output>",

	test({ target, assert, flushSync, logs }) {
		const [a, b, c] = target.querySelectorAll('button');
		a.click();
		b.click();
		c.click();
		flushSync();
		assert.htmlEqual(target.querySelector('output').innerHTML, '2 1');
		assert.deepEqual(logs, [5]);
	}
});
