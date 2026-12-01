import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.value', 'async.expr.update'],
	description: 'await is usable in if conditions (including else-if), each expressions, key block expressions and html tags, and these update when their dependencies change',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>more</button><p>even</p><ul><li>0</li><li>1</li></ul><span>2</span><div><b>2</b></div>',

	async test({ assert, target, tick }) {
		await tick();
		const [more] = target.querySelectorAll('button');
		assert.htmlEqual(
			target.innerHTML,
			'<button>more</button><p>even</p><ul><li>0</li><li>1</li></ul><span>2</span><div><b>2</b></div>'
		);

		more.click();
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<button>more</button><p>three</p><ul><li>0</li><li>1</li><li>2</li></ul><span>3</span><div><b>3</b></div>'
		);

		more.click();
		await tick();
		more.click();
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<button>more</button><p>odd</p><ul><li>0</li><li>1</li><li>2</li><li>3</li><li>4</li></ul><span>5</span><div><b>5</b></div>'
		);
	}
});
