import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.attributes'],
	description: 'Attributes, event attributes, class:, style:, use:, attachments and bind:this apply to the created element',
	kind: 'runtime',
	html: '<div class="a active" style="color: red;"></div><button>off</button><output>div</output>',
	ssrHtml: '<div class="a active" style="color: red;"></div><button>off</button><output></output>',
	test({ target, flushSync, logs, assert }) {
		const div = target.querySelector('div');
		div.click();
		target.querySelector('button').click();
		flushSync();
		assert.equal(div.className, 'a');
		assert.deepEqual(logs.slice().sort(), ['action div', 'attach div', 'click']);
	}
});
