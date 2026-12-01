import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.exports', 'conformance.runtime.exports.ssr'],
	description: 'The ssr profile provides svelte/server with the export render, a function (server mode only: the module belongs to the ssr profile)',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		assert.equal(typeof module.server.render, 'function');
	}
});
