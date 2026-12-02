import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled'],
	description: 'Await blocks inside a snippet rendered twice, component children, svelte:element and a key block show the pending branch and then the then branch',
	kind: 'runtime',
	html: '<button>resolve</button><p><i>…</i><i>…</i></p><span><i>…</i></span><section><i>…</i></section><u>…</u>',

	async test({ target, assert }) {
		target.querySelector('button').click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(target.innerHTML, '<button>resolve</button><p><i>ok</i><i>ok</i></p><span><i>ok</i></span><section><i>ok</i></section><u>ok</u>');
	}
});
