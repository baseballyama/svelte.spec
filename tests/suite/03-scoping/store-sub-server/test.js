import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.server"],
	description: "Server rendering subscribes once, reads the value, and unsubscribes when the component has rendered",
	kind: 'ssr',
	html: "<p>ww</p>",

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['s: subscribe', ['script', 'v'], 's: set "w"', 's: unsubscribe']);
	}
});
