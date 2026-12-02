import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.insert', 'each.keyed.remove'],
	description: 'When the key expression depends on state that changes, every element gets a new key: the old items are removed and new items are created (svelte test each-block-keyed-dynamic-key; client only, the count is read after an update)',
	kind: 'runtime',
	modes: ['client'],
	html: '<button>change</button><button>log</button><p><span>foo</span><span>bar</span></p>',

	test({ target, assert, flushSync, logs }) {
		const [change, log] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		const before = [...p.children];
		change.click();
		flushSync();
		log.click();
		assert.deepEqual(logs, [4]);
		assert.htmlEqual(p.innerHTML, '<span>foo</span><span>bar</span>');
		assert.notEqual(p.children[0], before[0]);
		assert.notEqual(p.children[1], before[1]);
	}
});
