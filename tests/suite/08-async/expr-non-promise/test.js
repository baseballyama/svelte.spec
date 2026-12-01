import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.value'],
	description: 'Awaiting a value that is not a promise yields the value itself',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>1</button>',

	async test({ assert, target, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
