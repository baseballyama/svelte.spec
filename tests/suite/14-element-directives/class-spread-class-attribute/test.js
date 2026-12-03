import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));

export default defineTest({
	spec: ['class.spread', 'class.update'],
	description: 'On an element with a spread attribute and a class attribute, class: directives apply on top of the class attribute after it changes, and the other spread attributes are kept',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		// the text of the class attribute is implementation-defined (Annex E), so only the set of classes is compared
		assert.deepEqual(classes(target, 'input'), ['dark']);
		assert.equal(target.querySelector('input').dataset.rest, 'true');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'input'), ['dark focused']);
		assert.equal(target.querySelector('input').dataset.rest, 'true');
	},
	testServer({ html, assert }) {
		const template = document.createElement('template');
		template.innerHTML = html;
		assert.deepEqual(classes(template.content, 'input'), ['dark']);
		assert.equal(template.content.querySelector('input').dataset.rest, 'true');
	}
});
