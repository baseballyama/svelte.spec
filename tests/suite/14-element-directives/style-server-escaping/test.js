import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.server'],
	description: 'Server rendering escapes the serialized style attribute value',
	kind: 'runtime',
	test({ target, assert }) {
		assert.equal(target.querySelector('p').style.getPropertyValue('--label'), '"A&B" <x>');
	},
	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		// the value cannot break out of the attribute: the p has only its style attribute
		assert.deepEqual([...template.content.querySelector('p').attributes].map((a) => a.name), ['style']);
		assert.equal(template.content.querySelector('p').style.getPropertyValue('--label'), '"A&B" <x>');
	}
});
