import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.get-present', 'lib.reactivity.set.has-present', 'lib.reactivity.date.getter', 'lib.reactivity.url.component', 'lib.reactivity.params.read', 'lib.reactivity.subscriber.update'],
	description: 'In development mode the classes of svelte/reactivity and createSubscriber notify exactly as in production mode',
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const set = new m.SvelteSet([1]);
		const date = new m.SvelteDate(0);
		const url = new m.SvelteURL('https://a.test/?q=1');
		const params = new m.SvelteURLSearchParams('x=1');
		let update = () => {};
		const subscribe = m.createSubscriber((u) => {
			update = u;
		});
		let external = 0;
		const log = [];
		const stops = [
			m.watch(log, () => `map ${map.get('a')}`),
			m.watch(log, () => `set ${set.has(1)}`),
			m.watch(log, () => `date ${date.getTime()}`),
			m.watch(log, () => `url ${url.pathname}`),
			m.watch(log, () => `params ${params.get('x')}`),
			m.watch(log, () => {
				subscribe();
				return `sub ${external}`;
			})
		];
		flushSync();
		assert.deepEqual(log.splice(0), ['map 1', 'set true', 'date 0', 'url /', 'params 1', 'sub 0']);
		map.set('a', 2);
		set.delete(1);
		date.setTime(5);
		url.pathname = '/p';
		params.set('x', '2');
		external = 1;
		update();
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['date 5', 'map 2', 'params 2', 'set false', 'sub 1', 'url /p']);
		map.set('b', 1);
		set.delete(99);
		url.hash = '#x';
		flushSync();
		assert.deepEqual(log.splice(0), []);
		stops.forEach((s) => s());
	}
});
