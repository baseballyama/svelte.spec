import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.destroy', 'async.abort.effect'],
	description: 'Signals obtained in an effect and in an async derived are aborted when they are destroyed (client only: effects do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync, logs }) {
		await tick();
		const [toggle] = target.querySelectorAll('button');
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>value</p>');
		assert.deepEqual(logs, []);

		toggle.click();
		flushSync();
		assert.deepEqual(logs.sort(), ['effect aborted', 'expression aborted']);
	}
});
