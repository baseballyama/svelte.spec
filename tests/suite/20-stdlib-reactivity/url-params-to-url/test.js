import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.params-to-url"],
	description: "Changing url.searchParams updates the query of the URL and re-runs search and href readers",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://example.com/p?b=2#h');
		const log = [];
		const stop = m.watch(log, () => url.search);
		const stop2 = m.watch(log, () => url.href);
		const stop3 = m.watch(log, () => `path ${url.pathname}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['?b=2', 'https://example.com/p?b=2#h', 'path /p']);
		url.searchParams.append('a', '1');
		flushSync();
		assert.deepEqual(log.splice(0), ['?b=2&a=1', 'https://example.com/p?b=2&a=1#h']);
		url.searchParams.sort();
		flushSync();
		assert.deepEqual(log.splice(0), ['?a=1&b=2', 'https://example.com/p?a=1&b=2#h']);
		url.searchParams.set('a', '3');
		flushSync();
		assert.deepEqual(log.splice(0), ['?a=3&b=2', 'https://example.com/p?a=3&b=2#h']);
		url.searchParams.delete('a');
		url.searchParams.delete('b');
		flushSync();
		assert.deepEqual(log.splice(0), ['', 'https://example.com/p#h']);
		stop();
		stop2();
		stop3();
	}
});
