import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.rerun', 'async.abort.reason', 'async.abort.effect'],
	description: 'getAbortSignal() can be called in the synchronous part of an async function passed to $derived.by; the signal is aborted with an Error when the derived is evaluated again before the function completes (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, logs }) {
		await new Promise((f) => setTimeout(f, 20));
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>0</p>');

		const [button] = target.querySelectorAll('button');
		button.click();
		await new Promise((f) => setTimeout(f, 20));
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>2</p>');
		assert.deepEqual(logs, ['aborted 1 true']);
	}
});
