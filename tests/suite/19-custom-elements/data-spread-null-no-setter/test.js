import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread', 'sec-applyspreadattributes'],
	description: 'A spread property that becomes null on a custom element without a setter of that name removes the attribute; it is not set to the String null',
	kind: 'runtime',
	html: '<ce-t-spread-null foo="a"></ce-t-spread-null><button>null</button>',

	test({ assert, target, flushSync }) {
		const [el] = target.querySelectorAll('ce-t-spread-null');
		target.querySelector('button').click();
		flushSync();
		assert.equal(el.hasAttribute('foo'), false);
	}
});
