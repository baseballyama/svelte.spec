import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.no-reset'],
	description: 'Destroying the component that set the title leaves document.title unchanged',
	kind: 'runtime',
	test({ target, document, flushSync, assert }) {
		assert.equal(document.title, 'child title');
		target.querySelector('button').click();
		flushSync();
		assert.equal(document.title, 'child title');
	}
});
