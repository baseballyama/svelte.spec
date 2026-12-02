import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/dynamic-component-transition and dynamic-if-component-transition
export default defineTest({
	spec: ['transition.outro.global', 'transition.outro.wait'],
	description: 'A transition inside a component rendered by svelte:component (also inside an else branch) plays its outro when its own block removes it',
	kind: 'runtime',
	ssrHtml: '<h1>Outside</h1><button>Hide</button><h1>Outside</h1><button>Hide</button>',

	test({ target, assert, flushSync, raf }) {
		raf.tick(100);
		const [a, b] = target.querySelectorAll('button');
		a.click();
		flushSync();
		b.click();
		flushSync();
		raf.tick(150);
		assert.htmlEqual(target.innerHTML, '<h1>Outside</h1><button style="opacity: 0.5;">Hide</button><h1>Outside</h1><button style="opacity: 0.5;">Hide</button>');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<h1>Outside</h1><h1>Outside</h1>');
	}
});
