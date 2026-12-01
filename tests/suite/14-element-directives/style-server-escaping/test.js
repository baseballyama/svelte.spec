import { defineTest } from '#harness';

export default defineTest({
	spec: ['style.server'],
	description: 'Server rendering escapes the serialized style attribute value',
	kind: 'runtime',
	test({ target, assert }) {
		assert.equal(target.querySelector('p').style.getPropertyValue('--label'), '"A&B" <x>');
	},
	testServer({ html, assert }) {
		assert.ok(!html.includes('"A&B"'));
		const template = document.createElement('template');
		template.innerHTML = html;
		assert.equal(template.content.querySelector('p').style.getPropertyValue('--label'), '"A&B" <x>');
	}
});
