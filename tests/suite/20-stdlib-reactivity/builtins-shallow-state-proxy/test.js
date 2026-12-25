import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.builtins.shallow'],
	description: 'A state proxy stored in a SvelteMap or SvelteSet is stored as given and stays reactive: a write of its property runs the reactions that read it (client only: no effect runs on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync }) {
		const log = [];
		const { proxy, map, set, stop } = module.run(log);
		flushSync();
		assert.equal(map.get('a'), proxy);
		assert.equal(set.has(proxy), true);
		assert.deepEqual(log, ['map 0', 'set 0']);
		proxy.count = 1;
		flushSync();
		assert.deepEqual(log, ['map 0', 'set 0', 'map 1', 'set 1']);
		stop();
	}
});
