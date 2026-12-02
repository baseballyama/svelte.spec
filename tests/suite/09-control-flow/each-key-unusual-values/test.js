import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.equality', 'each.keyed.reuse', 'each.keyed.order'],
	description: 'Keys may be any value: empty and non-ASCII strings, symbols, functions, null, undefined, bigints and booleans identify their items across a reorder',
	kind: 'runtime',
	html: '<button>reverse</button><p><span>string</span><span>string</span><span>string</span><span>symbol</span><span>function</span><span>object</span><span>undefined</span><span>bigint</span><span>boolean</span></p>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const before = [...p.children];
		button.click();
		flushSync();
		assert.deepEqual([...p.children], before.slice().reverse());
	}
});
