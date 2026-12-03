import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread', 'sec-applyspreadattributes'],
	description: 'A spread property whose name has upper-case letters reaches the setter of that name on a defined custom element, as an attribute with the same name does, and sets no attribute (client only: the server serializes attributes)',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, target }) {
		const [spread, attr] = target.querySelectorAll('ce-t-spread-camel');
		assert.deepEqual(attr.calls, ['z']);
		assert.deepEqual(spread.calls, ['y']);
		assert.equal(spread.hasAttribute('camelbar'), false);
	}
});
