import { defineTest } from '#harness';

const own = (logs) => logs.filter((entry) => Array.isArray(entry) && (entry[0] === 'value' || entry[0] === 'error'));

export default defineTest({
	spec: ['inspect.trace.transparent'],
	description: 'A traced async function resolves to the same value and rejects with the same error as without $inspect.trace (no hydrate mode: the promises created by the server render settle after the logs of that mode are cleared)',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },

	async test({ assert, logs }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(own(logs), [['value', 4], ['error', 'negative']]);
	},

	async testServer({ assert, logs }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(own(logs), [['value', 4], ['error', 'negative']]);
	}
});
