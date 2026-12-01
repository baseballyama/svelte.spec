import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.update'],
	description: 'await is usable in expressions inside snippets and each block items; new items show once their expressions have resolved',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>add</button><ul><li>10</li><li>20</li></ul>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>add</button><ul><li>10</li><li>20</li></ul>');

		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>add</button><ul><li>10</li><li>20</li><li>30</li></ul>');
	}
});
