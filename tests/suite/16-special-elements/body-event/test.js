import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.event', 'svelte-body.event.non-bubbling', 'svelte-window.no-output'],
	description: 'Event attributes of svelte:body listen on document.body, including non-bubbling events',
	kind: 'runtime',
	html: '<button>b</button>',
	test({ target, document, logs, assert }) {
		document.body.dispatchEvent(new window.MouseEvent('mouseenter'));
		document.body.dispatchEvent(new window.MouseEvent('mouseleave'));
		target.querySelector('button').click();
		assert.deepEqual(logs, ['enter', 'leave', 'button', 'body click']);
	}
});
