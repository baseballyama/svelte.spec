import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.set-same"],
	description: "A setter that leaves the normalized component unchanged re-runs nothing",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://example.com/p?x=1#h');
		const log = [];
		const stop = m.watch(log, () => `${url.pathname} ${url.search} ${url.hash} ${url.hostname}`);
		flushSync();
		url.pathname = 'p';
		url.search = 'x=1';
		url.hash = 'h';
		url.hostname = 'EXAMPLE.com';
		flushSync();
		assert.deepEqual(log, ['/p ?x=1 #h example.com']);
		stop();
	}
});
