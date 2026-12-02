import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.update', 'async.derived.equal'],
	description: 'A key block whose expression awaits keeps its content when a new run resolves to the same key, and recreates it when the key changes',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>reset</button><button>1</button><button>2</button><output><p>pending</p></output>',

	async test({ assert, target, tick }) {
		const [reset, one, two] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		one.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<h1>hello</h1>');
		const h1 = output.querySelector('h1');

		reset.click();
		await tick();
		one.click();
		await tick();
		assert.equal(output.querySelector('h1'), h1);

		reset.click();
		await tick();
		two.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<h1>hello</h1>');
		assert.notEqual(output.querySelector('h1'), h1);
	}
});
