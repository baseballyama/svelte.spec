import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.server', 'derived.server.outside-render', 'derived.class-field'],
	description: "On the server, a derived field declared by a constructor assignment to this['x'] reads like on the client (expected failure: the reference server output calls an undefined private field and throws a TypeError)",
	kind: 'runtime',
	modes: ['server'],
	testServer({ assert, module, logs }) {
		module.run();
		assert.deepEqual(logs, [2, 4]);
	}
});
