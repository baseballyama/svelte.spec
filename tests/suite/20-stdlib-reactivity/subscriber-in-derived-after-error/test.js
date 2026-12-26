import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.subscriber.update', 'reactivity.inv.termination'],
	description: "After an exception of an effect ended an earlier flush, the flush that updates a derived that creates its own subscriber ends (client and hydrate: no effect runs on the server)",
	kind: 'runtime',
	isolate: true, // the exception leaves a batch behind in the reference
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [fail, update] = target.querySelectorAll('button');
		fail.click();
		assert.throws(() => flushSync(), /boom/);
		update.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1');
	}
});
