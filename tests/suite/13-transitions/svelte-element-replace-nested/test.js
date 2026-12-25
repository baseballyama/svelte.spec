import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.svelte-element.replace'],
	description: 'When the tag of svelte:element changes, no intro plays for the new content, also when the content has another svelte:element',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [button] = target.querySelectorAll('button');
		// on the client, mount may play the initial intros
		raf.tick(100);
		logs.length = 0;

		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>section</button><section><p class="child"></p><b></b></section>');
		assert.deepEqual(logs, []);
	}
});
