import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.create', 'svelte-element.attributes'],
	description: 'A textarea svelte:element is created empty; an enumerated attribute such as draggable="false" is applied as on a regular element',
	kind: 'runtime',
	html: '<textarea></textarea><div draggable="false"></div>',
	test({ target, assert }) {
		const div = target.querySelector('div');
		assert.equal(div.getAttribute('draggable'), 'false');
		assert.equal(div.draggable, false);
	}
});
