import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.customizable-select.rich'],
	description: 'On a host whose HTML parser drops elements inside option (jsdom), static rich option content is rendered with its elements on the client and after hydration, and the nodes after the select are kept',
	kind: 'runtime',
	test: ({ target, assert }) => {
		const options = target.querySelectorAll('option');
		assert.deepEqual([...options].map((o) => o.textContent), ['Bold Option', 'Italic Option', 'Plain Option']);
		assert.equal(options[0].querySelector('strong')?.textContent, 'Bold');
		assert.equal(options[1].querySelector('em')?.textContent, 'Italic');
		assert.equal(options.length, 3);
		assert.equal(target.querySelector('p')?.textContent, 'after');
	}
});
