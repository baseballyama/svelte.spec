import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.global', 'transition.outro.local', 'transition.outro.wait'],
	description: 'When an if branch is removed, the global outros of elements in nested blocks, inside a child component and on svelte:element, play, while local outros there do not; the whole branch stays until the global outros finish',
	kind: 'runtime',
	html: '<button>hide</button><p class="child-global"></p><p class="child-local"></p><span class="element-global"></span><span class="element-local"></span>',

	test({ target, assert, flushSync, raf, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		raf.tick(50);
		assert.deepEqual([...logs].sort(), ['child-global', 'element-global']);
		assert.equal(target.querySelectorAll('p, span').length, 4);
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
	}
});
