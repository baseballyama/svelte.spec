import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));

export default defineTest({
	spec: ['class.spread', 'class.update'],
	description: 'On an element with a spread attribute and a class attribute, class: directives apply on top of the class attribute after it changes, and the other spread attributes are kept',
	kind: 'runtime',
	html: '<button>focus</button><input class="dark" data-rest="true">',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'input'), ['dark focused']);
		assert.equal(target.querySelector('input').dataset.rest, 'true');
	}
});
