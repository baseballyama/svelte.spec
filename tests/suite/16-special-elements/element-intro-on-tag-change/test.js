import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.intro'],
	description: 'Intros run when the element appears from a falsy tag, not when the tag changes between strings (client only: intros are a client feature)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, logs, assert, raf }) {
		const [p, h2] = target.querySelectorAll('button');
		p.click();
		flushSync();
		raf.tick(1);
		h2.click();
		flushSync();
		raf.tick(2);
		assert.htmlEqual(target.innerHTML, '<h2>x</h2><button>p</button><button>h2</button>');
		assert.deepEqual(logs, ['intro p']);
	}
});
