import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.action'],
	description: 'use:, attachments and bind:this on svelte:window receive the window object and are cleaned up',
	kind: 'runtime',
	html: '<p>true</p><button>hide</button>',
	ssrHtml: '<p>false</p><button>hide</button>',
	test({ target, flushSync, logs, assert }) {
		assert.deepEqual([...logs].sort(), ['action true', 'attach true']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.slice(2).sort(), ['action destroy', 'attach cleanup']);
	}
});
