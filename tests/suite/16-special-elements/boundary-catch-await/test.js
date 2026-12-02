import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.update', 'svelte-boundary.failed'],
	description: 'An exception thrown by the then or catch branch of an await block, and the rejection of an await block without a catch branch, are handled by the enclosing boundary',
	kind: 'runtime',
	html: '<p>loading then</p><p>loading catch</p><p>loading rejection</p>',
	async test({ target, tick, instance, assert }) {
		instance.settle();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: then</p><p>failed: catch</p><p>failed: rejection</p>');
	}
});
