import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.value', 'async.expr.update'],
	description: 'await is usable in attribute values, class and style directives, spread attributes, component props and the this attribute of svelte:element',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>more</button><div id="id1" style="color: blue;" data-n="1"></div><span>10</span><article>1</article>',

	async test({ assert, target, tick }) {
		await tick();
		const [more] = target.querySelectorAll('button');
		assert.htmlEqual(
			target.innerHTML,
			'<button>more</button><div id="id1" style="color: blue;" data-n="1"></div><span>10</span><article>1</article>'
		);

		more.click();
		await tick();
		assert.htmlEqual(
			target.innerHTML,
			'<button>more</button><div id="id2" class="active" style="color: red;" data-n="2"></div><span>20</span><section>2</section>'
		);
	}
});
