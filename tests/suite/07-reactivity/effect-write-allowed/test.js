import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.effects-may-write'],
	description: 'Effects ($effect and $effect.pre) may write sources; the writes schedule the dependents',
	kind: 'runtime',
	ssrHtml: '<button>inc</button><p>0 0</p>',
	html: '<button>inc</button><p>1 0</p>',
	modes: ['client', 'server'],
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2 2</p>');
	}
});
