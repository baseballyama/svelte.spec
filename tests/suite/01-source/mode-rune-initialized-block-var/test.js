import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference', 'store.sub.rune-declared-by-rune'],
	description: 'A var declaration in a block that is initialized by a rune call is not a store of the rune name',
	kind: 'runtime',
	html: '<button>0</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
