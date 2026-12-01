import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.protocol-port"],
	description: "Setting the protocol to a scheme whose default port is the current port clears the port and re-runs port readers",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('http://example.com:443/');
		const log = [];
		const stop = m.watch(log, () => url.port);
		flushSync();
		url.protocol = 'https:';
		flushSync();
		assert.deepEqual(log, ['443', '']);
		stop();
	}
});
