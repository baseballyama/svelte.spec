import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.event', 'svelte-window.no-output'],
	description: 'Event attributes of svelte:document listen on document, including events bubbling to it',
	kind: 'runtime',
	html: '<button>b</button>',
	test({ target, document, logs, assert }) {
		document.dispatchEvent(new window.Event('visibilitychange'));
		target.querySelector('button').click();
		assert.deepEqual(logs, ['doc visibilitychange', 'button', 'doc click']);
	}
});
