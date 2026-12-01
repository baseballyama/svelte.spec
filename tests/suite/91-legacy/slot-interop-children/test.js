import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.interop-children'],
	description: 'Default slot content passed by a legacy component is the children snippet of a runes-mode child',
	kind: 'runtime',
	html: '<div><button>0</button></div>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><button>1</button></div>');
	}
});
