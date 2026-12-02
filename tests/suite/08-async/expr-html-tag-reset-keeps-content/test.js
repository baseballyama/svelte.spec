import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.commit', 'async.suspending.positions'],
	description: 'While the promise read by an html tag is pending again, the earlier HTML stays; the new HTML replaces it when the promise resolves',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>reset</button><button>a</button><button>b</button><output><p>pending</p></output>',

	async test({ assert, target, tick }) {
		const [reset, a, b] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		a.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<div><b>x</b></div>');
		const first = output.firstElementChild;

		reset.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<div><b>x</b></div>');

		b.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<div><i>y</i></div>');
	}
});
