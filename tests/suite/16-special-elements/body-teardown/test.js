import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.event.teardown', 'svelte-body.action'],
	description: 'Listeners, actions and attachments of svelte:body receive document.body and are torn down',
	kind: 'runtime',
	test({ target, document, flushSync, logs, assert }) {
		document.body.dispatchEvent(new window.MouseEvent('mouseenter'));
		target.querySelector('button').click();
		flushSync();
		document.body.dispatchEvent(new window.MouseEvent('mouseenter'));
		assert.deepEqual(logs.slice(0, 2).sort(), ['action true', 'attach true']);
		assert.equal(logs[2], 'enter');
		assert.deepEqual(logs.slice(3).sort(), ['cleanup', 'destroy']);
	}
});
