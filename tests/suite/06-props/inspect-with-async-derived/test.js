import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.init', 'inspect.with.update'],
	description: 'With experimental.async, inspecting an async derived and a derived of it reports the resolved values (ported from runtime-runes/async-derived-inspect; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true, experimental: { async: true } },

	async test({ target, assert, tick, logs }) {
		await tick();
		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
		assert.deepEqual(logs, [
			['v', 'init', 2],
			['doubled', 'init', 4],
			['v', 'update', 4],
			['doubled', 'update', 8]
		]);
	}
});
