import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.comment.preserved'],
	description: 'Preserved comments in a block branch are created with the branch, removed with it and created again (client only, see the note on server output of preserved comments)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { preserveComments: true, runes: true },
	test: ({ target, assert, flushSync }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		const comments = () => [...div.childNodes].filter((n) => n.nodeType === 8 && /** @type {Comment} */ (n).data.trim() !== '').map((n) => /** @type {Comment} */ (n).data);
		assert.deepEqual(comments(), [' a ', ' b ']);
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(comments(), []);
		assert.equal(div.querySelector('p'), null);
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(comments(), [' a ', ' b ']);
	}
});
