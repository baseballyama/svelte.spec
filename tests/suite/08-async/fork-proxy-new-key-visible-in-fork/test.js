import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.reverted', 'async.fork.discard', 'state.proxy.has', 'state.proxy.ownkeys'],
	description: 'A property that the function of a fork adds to a state proxy is seen by `in` and Object.keys inside that function, and is absent again outside the fork and after it is discarded, also when a reaction has read the property with `in` before',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [button] = target.querySelectorAll('button');
		await tick();
		button.click();
		await tick();
		assert.deepEqual(logs, ['in fork: true x', 'outside: false ', 'discarded: false ']);
		assert.htmlEqual(target.innerHTML, '<p>false</p><button>run</button>');
	}
});
