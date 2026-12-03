import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.url.component', 'lib.reactivity.url.composite'],
	description: 'Assigning host re-runs the readers of hostname and of port (each only when it changed) and of host, origin and href, and not the readers of the other components',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://example.com:8080/p?q=1#h');
		const names = ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'search', 'hash', 'host', 'origin', 'href'];
		const log = [];
		const stops = names.map((n) => m.watch(log, () => `${n} ${url[n]}`));
		flushSync();
		log.length = 0;
		url.host = 'example.org:9090';
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['host example.org:9090', 'hostname example.org', 'href https://example.org:9090/p?q=1#h', 'origin https://example.org:9090', 'port 9090']);
		url.host = 'example.org:1';
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['host example.org:1', 'href https://example.org:1/p?q=1#h', 'origin https://example.org:1', 'port 1']);
		url.host = 'example.net:1';
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['host example.net:1', 'hostname example.net', 'href https://example.net:1/p?q=1#h', 'origin https://example.net:1']);
		stops.forEach((s) => s());
	}
});
