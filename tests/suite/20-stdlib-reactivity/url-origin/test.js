import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.url.composite', 'lib.reactivity.url.component'],
	description: 'origin returns the origin of the URL and its readers re-run when only the port, only the hostname or only the protocol changes, and not on other changes',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://example.com:8080/p');
		assert.equal(url.origin, 'https://example.com:8080');
		const log = [];
		const stop = m.watch(log, () => url.origin);
		flushSync();
		url.port = '9090';
		flushSync();
		url.pathname = '/q';
		url.hash = '#x';
		url.search = '?a=1';
		url.username = 'u';
		flushSync();
		url.hostname = 'example.org';
		flushSync();
		url.protocol = 'http:';
		flushSync();
		url.port = '';
		flushSync();
		assert.deepEqual(log, [
			'https://example.com:8080',
			'https://example.com:9090',
			'https://example.org:9090',
			'http://example.org:9090',
			'http://example.org'
		]);
		assert.equal(new m.SvelteURL('blob:https://a.test/x').origin, 'https://a.test');
		assert.equal(new m.SvelteURL('data:text/plain,x').origin, 'null');
		stop();
	}
});
