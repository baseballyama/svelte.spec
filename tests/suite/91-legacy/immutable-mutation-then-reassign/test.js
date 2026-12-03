import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality'],
	description: 'In an immutable component a mutation does not update the template, while assigning a new object does and shows the mutated value too (ported from runtime-legacy/immutable-mutate-object)',
	kind: 'runtime',
	html: '<button>0</button> <button>0</button>',
	test({ target, assert, flushSync }) {
		const [b1, b2] = target.querySelectorAll('button');
		b1.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>0</button> <button>0</button>');
		b2.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button> <button>2</button>');
	}
});
