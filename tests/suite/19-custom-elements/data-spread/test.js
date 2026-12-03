import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread'],
	description: 'Spread properties on custom elements follow ApplySpreadAttributes: a String reaches a property setter of a defined element; on an element that is not defined an object becomes an attribute, null sets neither an attribute nor a property and a function is neither an attribute nor a property (client only: the server serializes attributes)',
	kind: 'runtime',
	modes: ['client'],
	html: '<ce-t-spread-def other="o"></ce-t-spread-def><ce-t-spread-undef obj="[object Object]" s="x"></ce-t-spread-undef>',

	test({ assert, target }) {
		const def = target.querySelector('ce-t-spread-def');
		const undef = target.querySelector('ce-t-spread-undef');
		assert.deepEqual(def.calls, ['test']);
		assert.equal(def.hasAttribute('value'), false);
		assert.equal(Object.hasOwn(undef, 'obj'), false);
		assert.equal(undef.hasAttribute('n'), false);
		assert.equal(Object.hasOwn(undef, 'n'), false);
		assert.equal(undef.hasAttribute('f'), false);
		assert.equal(Object.hasOwn(undef, 'f'), false);
	}
});
