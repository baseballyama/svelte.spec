import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.params.lazy', 'derived.inert.paused'],
	description:
		'The parameters of an outro that read a $derived of the removed component, evaluated before, use its last value when its dependency changed in the flush that removes the component, and its current value when the dependency changed before',
	kind: 'runtime',
	runtimeWarnings: ['derived_inert'],

	test({ target, assert, flushSync, raf, logs }) {
		const [both, show, change, hide] = target.querySelectorAll('button');
		both.click();
		flushSync();
		assert.deepEqual(logs, ['out 10']);
		raf.tick(50);
		assert.equal(target.querySelector('p'), null);

		show.click();
		flushSync();
		change.click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '40');
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['out 10', 'out 40']);
	}
});
