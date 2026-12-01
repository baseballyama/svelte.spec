import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.value', 'async.derived.rerun'],
	description: 'An async derived holds the fulfilled value of its expression and is re-evaluated when its dependencies change',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>1</button><p>2</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>1</button><p>2</p>');

		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button><p>4</p>');
	}
});
