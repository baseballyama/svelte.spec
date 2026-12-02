import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.index', 'each.unkeyed.positional', 'each.item.reactive'],
	description: 'After items are inserted at the start, the index of keyed and unkeyed items is their new position, and mutating the last item updates it (svelte test each-updates-10)',
	kind: 'runtime',
	html: '<button>add</button><button>adjust</button><p><span>0@0</span></p><p><span>0@0</span></p>',

	test({ target, assert, flushSync }) {
		const [add, adjust] = target.querySelectorAll('button');
		const [keyed, unkeyed] = target.querySelectorAll('p');
		add.click();
		flushSync();
		add.click();
		flushSync();
		const expected = '<span>2@0</span><span>1@1</span><span>0@2</span>';
		assert.htmlEqual(keyed.innerHTML, expected);
		assert.htmlEqual(unkeyed.innerHTML, expected);

		adjust.click();
		flushSync();
		const adjusted = '<span>2@0</span><span>1@1</span><span>10@2</span>';
		assert.htmlEqual(keyed.innerHTML, adjusted);
		assert.htmlEqual(unkeyed.innerHTML, adjusted);
	}
});
