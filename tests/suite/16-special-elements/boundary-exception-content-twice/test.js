import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.remove-content', 'svelte-boundary.failed'],
	description:
		'An exception removes everything that the boundary shows, also after the reset functions of two exceptions were called one after the other. What the boundary shows between the second call and the exception is not asserted, because it is an open question (client and hydrate: the test updates state)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<b>content</b>',
	test({ target, instance, flushSync, logs, assert }) {
		instance.set({ bad: true });
		flushSync();
		assert.htmlEqual(target.innerHTML, '<i>failed</i>');
		instance.set({ worse: true });
		flushSync();
		assert.htmlEqual(target.innerHTML, '<i>failed</i>');
		assert.deepEqual(logs, ['onerror content', 'onerror failed']);

		instance.set({ bad: false });
		instance.reset(1);
		flushSync();
		assert.htmlEqual(target.innerHTML, '<b>content</b>');
		instance.reset(0);
		flushSync();

		instance.set({ later: true });
		flushSync();
		assert.htmlEqual(target.innerHTML, '<i>failed</i>');
	}
});
