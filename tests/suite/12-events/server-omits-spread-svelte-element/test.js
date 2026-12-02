import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.server.omitted'],
	description: 'Server rendering neither serializes nor evaluates the event attributes of an element with a spread attribute or of a svelte:element',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<button title="t">x</button><div>y</div>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
