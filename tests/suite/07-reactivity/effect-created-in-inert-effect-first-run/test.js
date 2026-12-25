import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.paused-not-run', 'reactivity.inv.inert-resume'],
	description: 'A pre effect that an effect of a paused branch creates has its first run at once; it does not run again while it is inert, and a user effect created in the same way does not run',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [go, count] = target.querySelectorAll('button');
		go.click();
		flushSync();
		assert.ok(target.querySelector('p') !== null);
		assert.deepEqual(logs, ['pre 0']);

		count.click();
		flushSync();
		assert.deepEqual(logs, ['pre 0']);
	}
});
