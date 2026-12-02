import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.collection.array', 'each.unkeyed.grow', 'each.unkeyed.shrink', 'each.fallback'],
	description: 'Mutating a state proxy array with push, pop, splice and by setting its length updates the each block (svelte test each-mutation-2)',
	kind: 'runtime',
	html: '<button>push</button><button>pop</button><button>splice</button><button>truncate</button><p><span>1</span><span>2</span><span>3</span></p>',

	test({ target, assert, flushSync }) {
		const [push, pop, splice, truncate] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		push.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>1</span><span>2</span><span>3</span><span>4</span>');
		pop.click();
		pop.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>1</span><span>2</span>');
		splice.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<span>1</span>');
		push.click();
		truncate.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, 'empty');
	}
});
