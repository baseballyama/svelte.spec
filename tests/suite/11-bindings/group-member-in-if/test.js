import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox', 'bind.group.member-removal', 'bind.group.order'],
	description: 'A checkbox group member inside an if block joins the group again when it is re-created, in document order, and takes its checkedness from the bound array (from the Svelte tests binding-input-group-if-gh-8372)',
	kind: 'runtime',

	async test({ target, assert, flushSync }) {
		const [toggle, ab] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const boxes = () => [...target.querySelectorAll('input[type=checkbox]')];

		ab.click();
		flushSync();
		assert.deepEqual(boxes().map((b) => b.checked), [true, true]);

		boxes()[0].click();
		flushSync();
		assert.equal(output.textContent, '["b"]');

		toggle.click();
		flushSync();
		boxes()[0].click();
		flushSync();
		assert.equal(output.textContent, '["a"]');

		toggle.click();
		flushSync();
		await Promise.resolve();
		assert.deepEqual(boxes().map((b) => b.checked), [true, false]);
		boxes()[1].click();
		flushSync();
		assert.equal(output.textContent, '["a","b"]');
	}
});
