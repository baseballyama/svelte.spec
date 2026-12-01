import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.shorthand", "style.server"],
	description: "Server rendering of a shorthand style: directive whose name is a store subscription reads the store and does not throw (server mode only; client mode is tested by style-shorthand-store)",
	kind: 'runtime',
	modes: ['server'],
	testServer({ html, assert, logs }) {
		assert.deepEqual(logs, ['subscribe', 'unsubscribe']);
		assert.match(html, /<p[ >]/);
	}
});
