import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.owned.effect'],
	description: 'An effect that creates a SvelteDate, SvelteURL or SvelteURLSearchParams, reads it and writes it in the same run is not scheduled again',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const log = [];
		const stops = [
			m.watch(log, () => {
				const date = new m.SvelteDate(0);
				const before = `date ${date.getTime()}`;
				date.setTime(1000);
				return before;
			}),
			m.watch(log, () => {
				const url = new m.SvelteURL('https://example.com/a?x=1');
				const before = `url ${url.href} ${url.pathname} ${url.search}`;
				url.pathname = '/b';
				url.search = '?x=2';
				return before;
			}),
			m.watch(log, () => {
				const params = new m.SvelteURLSearchParams('x=1');
				const before = `params ${params.get('x')} ${params.toString()}`;
				params.set('x', '2');
				params.append('y', '3');
				return before;
			}),
			m.watch(log, () => {
				const url = new m.SvelteURL('https://example.com/?x=1');
				const before = `searchParams ${url.searchParams.get('x')} ${url.href}`;
				url.searchParams.set('x', '2');
				return before;
			})
		];
		flushSync();
		flushSync();
		assert.deepEqual(log, [
			'date 0',
			'url https://example.com/a?x=1 /a ?x=1',
			'params 1 x=1',
			'searchParams 1 https://example.com/?x=1'
		]);
		for (const stop of stops) stop();
	}
});
