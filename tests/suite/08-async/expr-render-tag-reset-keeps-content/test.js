import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.commit', 'async.pending.not-for-updates', 'async.suspending.positions'],
	description: 'While the promise read by an argument of a render tag is pending again, the rendered snippet keeps showing the earlier argument',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>reset</button><button>a</button><button>b</button><output><p>pending</p></output>',

	async test({ assert, target, tick }) {
		const [reset, a, b] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		a.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<h1>hello</h1>');
		const first = output.firstElementChild;

		reset.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<h1>hello</h1>');

		b.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<h1>wheee</h1>');
	}
});
