import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.svelte-element.replace'],
	description: 'When the tag of svelte:element changes, the old element is removed immediately without outros and the new element plays no intros',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');
		// on the client, mount plays the initial intros
		raf.tick(100);
		logs.length = 0;

		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>section</button><section class="el"><span class="child"></span></section>');
		assert.deepEqual(logs, []);
	}
});
