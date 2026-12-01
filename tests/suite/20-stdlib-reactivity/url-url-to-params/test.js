import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.url.url-to-params"],
	description: "search and href replace the searchParams list; its readers re-run only if the serialization changed",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://example.com/a?foo=bar');
		const log = [];
		const stop = m.watch(log, () => url.searchParams.toString());
		const stop2 = m.watch(log, () => `size ${url.searchParams.size}`);
		flushSync();
		assert.deepEqual(log.splice(0), ['foo=bar', 'size 1']);
		url.pathname = '/b';
		url.href = 'https://example.com/c?foo=bar#hash';
		flushSync();
		assert.deepEqual(log.splice(0), []);
		url.search = '?foo=baz&x=1';
		flushSync();
		assert.deepEqual(log.splice(0), ['foo=baz&x=1', 'size 2']);
		url.href = 'https://example.com/';
		flushSync();
		assert.deepEqual(log.splice(0), ['', 'size 0']);
		assert.equal(url.searchParams.get('foo'), null);
		stop();
		stop2();
	}
});
