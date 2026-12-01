import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.svelte-element.toggle'],
	description: 'When the tag of svelte:element becomes nullish, the element is removed after its outros; when it becomes a tag name again, the new element plays its intros',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');
		// on the client, mount plays the initial intros
		raf.tick(100);
		logs.length = 0;

		button.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['child', 'el']);
		assert.ok(target.querySelector('div'));
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');

		logs.length = 0;
		button.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['child', 'el']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p class="el"><span class="child"></span></p>');
	}
});
