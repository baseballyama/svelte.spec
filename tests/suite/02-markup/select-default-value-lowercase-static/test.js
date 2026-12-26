import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.default-value', 'attr.runtime.static-name-exact'],
	description: 'A static defaultvalue in lower case selects the option in entirely static content (expected failure on the client: the reference applies no default)',
	kind: 'runtime',
	ssrHtml: '<div><select><option>1</option><option selected="">2</option></select></div>',
	test({ target, assert }) {
		const select = target.querySelector('select');
		assert.equal(select.value, '2');
		assert.equal(select.hasAttribute('defaultvalue'), false);
	}
});
