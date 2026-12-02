import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.missing-clauses'],
	description: 'When the promise fulfils and the block has no then clause, the pending content is removed and nothing is rendered',
	kind: 'runtime',
	html: '<button>resolve</button><output><i>pending</i></output>',

	async test({ target, assert }) {
		target.querySelector('button').click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(target.querySelector('output').innerHTML, '');
	}
});
