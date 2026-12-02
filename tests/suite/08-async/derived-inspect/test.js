import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.value', 'async.derived.rerun'],
	description: '$inspect of an async derived and of a synchronous derived that depends on it reports their initial values and, after a change, their new values once the batch is committed (development mode)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true }, dev: true },
	ssrHtml: '<button>2</button>',

	async test({ assert, target, tick, logs }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		logs.length = 0;
		button.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
		assert.deepEqual(logs, [['v', 'update', 4], ['doubled', 'update', 8]]);
	}
});
