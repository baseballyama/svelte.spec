import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.url.composite', 'sec-svelteurl-getters'],
	description: 'A reaction that read href re-runs when a write changes href without changing a component: an empty query or fragment added or removed',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const url = new m.SvelteURL('https://a.test/p');
		const log = [];
		const stop = m.watch(log, () => url.href);
		flushSync();
		url.search = '?';
		flushSync();
		url.hash = '#';
		flushSync();
		url.hash = '';
		flushSync();
		assert.deepEqual(log, ['https://a.test/p', 'https://a.test/p?', 'https://a.test/p?#', 'https://a.test/p?']);
		stop();
	}
});
