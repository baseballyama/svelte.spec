import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.dotted', 'component.dynamic.same'],
	description: 'A dotted component element in a keyed each block keeps its instances when the items are reordered (ported from runtime-runes/member-expression-component)',
	kind: 'runtime',
	html: '<button>flip</button><span>0:0</span><span>1:1</span><span>2:2</span>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>flip</button><span>2:2</span><span>1:1</span><span>0:0</span>');
	}
});
