import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.server.outside-render'],
	description: 'On the server, a derived created at the top level of a module reflects later writes to the state it reads (server only: the client case is derived-module-level)',
	kind: 'runtime',
	modes: ['server'],
	testServer({ assert, module, logs }) {
		module.run();
		assert.deepEqual(logs, [2, 10]);
	}
});
