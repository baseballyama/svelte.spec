import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.object'],
	description: 'An empty key of a class object that comes first adds no space before the next key',
	kind: 'runtime',
	html: '<p class="a"></p>',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').getAttribute('class'), 'a');
	}
});
