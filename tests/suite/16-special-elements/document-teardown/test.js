import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.event.teardown', 'svelte-document.bind.teardown', 'svelte-document.action'],
	description: 'Listeners, bindings and actions of svelte:document are torn down with the component',
	kind: 'runtime',
	test({ target, document, flushSync, logs, assert }) {
		const output = target.querySelector('output');
		assert.equal(output.textContent, document.visibilityState);
		target.querySelector('button').click();
		flushSync();
		Object.defineProperty(document, 'visibilityState', { value: 'changed', configurable: true });
		try {
			document.dispatchEvent(new window.Event('visibilitychange'));
			flushSync();
			assert.notEqual(output.textContent, 'changed');
			assert.deepEqual(logs, ['action true', 'destroy']);
		} finally {
			delete document.visibilityState;
		}
	}
});
