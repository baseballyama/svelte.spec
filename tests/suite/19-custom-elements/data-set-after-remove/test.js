import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.undefined-primitive', 'ce.data.update', 'sec-setcustomelementdata'],
	description: 'On a custom element that is not defined, the values "x", null and "x" set the attribute, remove it and set it again: the removal forgets the value set before',
	kind: 'runtime',
	html: '<ce-t-set-after-remove foo="x"></ce-t-set-after-remove><button>next</button>',

	test({ assert, target, flushSync }) {
		const [el] = target.querySelectorAll('ce-t-set-after-remove');
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.equal(el.getAttribute('foo'), null);
		button.click();
		flushSync();
		assert.equal(el.getAttribute('foo'), 'x');
	}
});
