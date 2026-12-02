import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.svelte-element', 'attach.cleanup'],
	description: 'When the tag of svelte:element becomes nullish its attachment is cleaned up; when it becomes a tag again the attachment is applied to the new element',
	kind: 'runtime',
	html: '<button>toggle</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p></p>');
		assert.deepEqual(logs, [['attach', 'DIV'], ['cleanup', 'DIV'], ['attach', 'P']]);
	}
});
