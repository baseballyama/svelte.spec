import { defineTest } from '#harness';

export default defineTest({
	spec: [
		'lib.reactivity.map.getorinsert-tracks',
		'lib.reactivity.set.set-methods',
		'lib.reactivity.set.set-like-result',
		'sec-stdlib-reactivity-creation-run'
	],
	description: 'A run of an effect does not depend on a SvelteMap that it created or on a SvelteSet that union returned to it, whose methods it called; it depends on the receiver of union, which it did not create (client only: no effect runs on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync }) {
		const log = [];
		const { base, own, stop } = module.run(log);
		flushSync();
		own.map.set('k', 'w');
		own.set.add(3);
		own.set.delete(1);
		flushSync();
		assert.deepEqual(log, ['vtrue2']);
		base.add(4);
		flushSync();
		assert.deepEqual(log, ['vtrue2', 'vtrue3']);
		stop();
	}
});
