import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-pattern'],
	description: 'The then value and the catch error may be destructuring patterns',
	kind: 'runtime',
	html: '<p>1:2:1</p><p>...</p>',

	async test({ target, assert }) {
		await new Promise((r) => setTimeout(r, 0));
		assert.htmlEqual(target.querySelectorAll('p')[1].innerHTML, 'E');
	}
});
