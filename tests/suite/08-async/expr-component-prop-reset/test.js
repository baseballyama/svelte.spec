import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.batch.wait', 'async.pending.not-for-updates'],
	description: 'A component prop whose value awaits keeps the child showing the earlier value while a new promise is pending, and passes the new value once it resolves',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<button>reset</button><button>hello</button><button>again</button><p>pending</p>',

	async test({ assert, target, tick }) {
		const [reset, hello, again] = target.querySelectorAll('button');
		const head = '<button>reset</button><button>hello</button><button>again</button>';

		hello.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<h1>hello</h1>');

		reset.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<h1>hello</h1>');

		again.click();
		await tick();
		assert.htmlEqual(target.innerHTML, head + '<h1>hello again</h1>');
	}
});
