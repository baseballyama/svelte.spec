import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.dispatch', 'event.replay.attributes-removed'],
	description: 'Legacy mode, dev mode: load events received before hydration by img elements inside each and if blocks, and by a link element of a child component, are dispatched again after hydration, and the hydrated elements have the attributes that client rendering gives them. Hydrate only: the replay concerns server-rendered HTML.',
	kind: 'runtime',
	compileOptions: { runes: false, dev: true },
	modes: ['hydrate'],
	async test({ target, assert, logs }) {
		await Promise.resolve();
		await Promise.resolve();
		await new Promise((r) => setTimeout(r));
		assert.deepEqual(logs, [['img loaded', 'a'], ['img loaded', 'b'], ['link loaded', 'child']]);
		assert.htmlEqual(target.innerHTML, '<img alt="a"><img alt="b"><link rel="stylesheet" href="data:text/css,">');
	}
});
