import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.builtins.untracked'],
	description: 'Reads of SvelteSet, SvelteDate, SvelteURL and SvelteURLSearchParams inside untrack return the current contents and do not make the effect depend on them; reads outside any reaction return the same results',
	kind: 'runtime',

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1]);
		const date = new m.SvelteDate(0);
		const url = new m.SvelteURL('https://a.test/x?q=1');
		const params = new m.SvelteURLSearchParams('a=1');
		const read = () =>
			[set.has(1), set.size, [...set].join(','), date.getTime(), date.toISOString(), url.href, url.searchParams.get('q'), params.get('a'), params.size].join(' ');
		assert.equal(read(), 'true 1 1 0 1970-01-01T00:00:00.000Z https://a.test/x?q=1 1 1 1');
		const log = [];
		const stop = m.watch(log, () => m.untrack(read));
		flushSync();
		set.add(2);
		set.delete(1);
		date.setTime(1000);
		url.pathname = '/y';
		url.searchParams.set('q', '2');
		params.append('b', '2');
		flushSync();
		assert.deepEqual(log, ['true 1 1 0 1970-01-01T00:00:00.000Z https://a.test/x?q=1 1 1 1']);
		assert.equal(read(), 'false 1 2 1000 1970-01-01T00:00:01.000Z https://a.test/y?q=2 2 1 2');
		stop();
	}
});
