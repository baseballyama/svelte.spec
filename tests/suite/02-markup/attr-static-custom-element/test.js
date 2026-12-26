import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.static'],
	description: 'The requirement on static attributes excludes custom elements: a static attribute with a property setter is assigned to the property, another one is a content attribute (client only: hydration keeps the attributes of the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert }) {
		const el = target.querySelector('attr-static-ce');
		assert.equal(el.seen, 'x');
		assert.equal(el.hasAttribute('foo'), false);
		assert.equal(el.getAttribute('bar'), 'y');
	}
});
