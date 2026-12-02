import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary', 'async.expr.update'],
	description: 'An async expression that throws synchronously on an update makes the boundary show its failed snippet while the rest of the update is applied; after reset, the expression is evaluated again with the current state (development mode)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true }, dev: true },
	html: '<button>clicks: 0</button><p>pending</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 0</button><p>0</p>');

		const [button] = target.querySelectorAll('button');
		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button><p>1</p>');

		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 2</button><button>retry</button>');

		button.click();
		await tick();
		const [, retry] = target.querySelectorAll('button');
		retry.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 3</button><p>3</p>');

		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>clicks: 4</button><p>4</p>');
	}
});
