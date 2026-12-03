import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.default-value'],
	description: 'A text-only defaultValue attribute of a select selects the matching option and is not set as a DOM attribute, on the client and on the server',
	kind: 'runtime',
	html: '<select><option>a</option><option selected="">b</option><option>c</option></select>',
	test: ({ target, assert }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.equal(select.value, 'b');
		assert.equal(select.hasAttribute('defaultValue'), false);
		assert.equal(select.hasAttribute('defaultvalue'), false);
	}
});
