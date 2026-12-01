import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.server.omitted"],
	description: "Server rendering neither serializes event attributes nor evaluates their handler expressions",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>x</button><input>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
