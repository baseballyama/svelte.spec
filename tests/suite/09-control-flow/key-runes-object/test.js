import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.same', 'key.change', 'key.equality'],
	description: 'In runes mode, an object key is compared by identity: the content is kept when the same object is mutated or the key reads the same symbol from a new object, and recreated when the key becomes another object (svelte test key-unchanged-value)',
	kind: 'runtime',
	html: '<button>new outer</button><button>mutate</button><button>replace</button><p><span>1</span></p><p><b>1</b></p>',

	test({ target, assert, flushSync }) {
		const [newOuter, mutate, replace] = target.querySelectorAll('button');
		const span = target.querySelector('span');
		const b = target.querySelector('b');

		newOuter.click();
		mutate.click();
		flushSync();
		assert.equal(target.querySelector('span'), span);
		assert.equal(target.querySelector('b'), b);
		assert.htmlEqual(span.outerHTML, '<span>2</span>');
		assert.htmlEqual(b.outerHTML, '<b>2</b>');

		replace.click();
		flushSync();
		assert.notEqual(target.querySelector('b'), b);
		assert.htmlEqual(target.querySelector('b').outerHTML, '<b>2</b>');
	}
});
