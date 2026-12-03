import { defineTest } from '#harness';

const own = (logs) => logs.filter((entry) => entry === 'label' || (Array.isArray(entry) && entry[0] === 'value'));

export default defineTest({
	spec: ['inspect.trace.label', 'inspect.trace.transparent'],
	description: 'In development mode on the client, the label expression of a traced async function is evaluated exactly once for one invocation that completes normally; server rendering never evaluates it (no hydrate mode: the promise created by the server render settles after the logs of that mode are cleared)',
	kind: 'runtime',
	modes: ['client', 'server'],
	compileOptions: { dev: true },

	async test({ assert, logs }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(own(logs), ['label', ['value', 2]]);
	},

	async testServer({ assert, logs }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(own(logs), [['value', 2]]);
	}
});
