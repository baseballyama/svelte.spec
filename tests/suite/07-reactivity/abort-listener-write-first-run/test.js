import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.listener-writes', 'reactivity.inv.no-lost-updates'],
	description: 'During its first run, an effect reads a source and then a derived whose evaluation aborts the signal of its previous run; the abort listener writes the source, so the effect runs again (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		assert.equal(module.get(), 0);
		module.set(1);
		const unwatch = module.watch();
		flushSync();
		assert.deepEqual(logs.splice(0), ['effect 0', 'effect 5']);
		unwatch();
		stop();
	}
});
