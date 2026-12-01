import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.multiple'],
	description: 'Each slot element renders its own copy of the slot content, and each copy is updated',
	kind: 'runtime',
	html: '<button slot="a">0</button><hr><button slot="a">0</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button slot="a">1</button><hr><button slot="a">1</button>');
	}
});
