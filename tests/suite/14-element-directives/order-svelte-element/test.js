import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.order.svelte-element", "use.timing"],
	description: "The actions and attachments of an element rendered by svelte:element run before those of its content and before the $effects of components in its content, with the content already created",
	kind: 'runtime',
	html: '<button>tag</button><div><span>x</span><b></b></div><p></p>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [
			['outer attach', true, 2],
			['outer action', true, 2],
			['inner attach', true, 0],
			['inner action', true, 0],
			'child attach',
			'child effect',
			['sibling', true, 0],
			'top effect'
		]);
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [
			['outer attach', true, 2],
			['outer action', true, 2],
			['inner attach', true, 0],
			['inner action', true, 0],
			'child attach',
			'child effect'
		]);
	}
});
