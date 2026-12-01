import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.update'],
	description: 'await is usable in {@const} declarations and in render tag arguments',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>more</button><p>2</p><span>3</span>',

	async test({ assert, target, tick }) {
		await tick();
		const [more] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>more</button><p>2</p><span>3</span>');

		more.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>more</button><p>4</p><span>6</span>');
	}
});
