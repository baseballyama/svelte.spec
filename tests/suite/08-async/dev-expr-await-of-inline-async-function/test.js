import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored', 'async.expr.update'],
	description: 'In development mode, calling an async function that suspends after an await of an async expression does not end the reactive context of the expression: later reads and awaits of the expression are tracked',
	kind: 'runtime',
	compileOptions: { dev: true, experimental: { async: true } },
	ssrHtml: '<button>count</button><button>suffix</button><p>1</p><p>a</p>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		const [count, suffix] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>count</button><button>suffix</button><p>1</p><p>a</p>');
		count.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>count</button><button>suffix</button><p>2</p><p>a</p>');
		suffix.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>count</button><button>suffix</button><p>2</p><p>b</p>');
	}
});
