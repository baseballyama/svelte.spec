import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.unsafe-mutation', 'lib.reactivity.map.get-absent'],
	description: 'A derived that fills a module-level SvelteMap inside untrack and then reads the new key evaluates without error and keeps updating when its inputs change (ported from runtime-runes/untracked-derived-local)',
	kind: 'runtime',
	html: '<p>3,2,1</p><button>add</button><button>touch</button>',

	test({ target, assert, flushSync }) {
		const [add, touch] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		add.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '4,3,2,1');
		touch.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '1,4,3,2');
	}
});
