import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-outro-cleanup-write
export default defineTest({
	spec: ['transition.outro.teardown-view', 'transition.outro.wait'],
	description: 'A teardown run when content is destroyed after its outro may write state; the write is applied and rendered',
	kind: 'runtime',
	html: '<button>hide</button><output>0</output><div><p>child</p></div>',

	async test({ target, assert, flushSync, raf, tick }) {
		target.querySelector('button')?.click();
		flushSync();
		raf.tick(110);
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><output>1</output>');
	}
});
