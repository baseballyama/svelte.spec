import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.removed'],
	description: 'A spread value property that disappears leaves no value attribute on an element that is not a form control',
	kind: 'runtime',
	html: '<button>remove</button><progress value="3" max="5"></progress><meter value="3" max="5"></meter><li value="3">a</li><data value="x">b</data>',
	test: ({ target, assert, flushSync }) => {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>remove</button><progress max="5"></progress><meter max="5"></meter><li>a</li><data>b</data>');
	}
});
