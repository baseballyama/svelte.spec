import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread'],
	description: 'When a spread property of an element that is not defined changes from a String to null, the existing attribute is removed and no property is assigned (client and hydrate: the update is applied by the client)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>clear</button><ce-t-spread-null s="x"></ce-t-spread-null>',

	test({ assert, target, flushSync }) {
		const el = target.querySelector('ce-t-spread-null');
		assert.equal(el.getAttribute('s'), 'x');
		target.querySelector('button').click();
		flushSync();
		assert.equal(el.hasAttribute('s'), false);
		assert.equal(Object.hasOwn(el, 's'), false);
	}
});
