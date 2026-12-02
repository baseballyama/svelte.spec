import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.deep', 'inspect.with.update', 'inspect.snapshot'],
	description: 'Inspecting a SvelteMap or SvelteSet passes a copy of the collection and causes an update when it changes (ported from runtime-runes/inspect-map-set; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },

	test({ target, assert, logs }) {
		const [map, set] = target.querySelectorAll('button');
		map.click();
		set.click();
		assert.deepEqual(logs, [
			['map', 'init', true, []],
			['set', 'init', true, []],
			['map', 'update', true, [['a', 'b']]],
			['set', 'update', true, ['a']]
		]);
	}
});
