import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-derived-uninitialized
export default defineTest({
	spec: ['transition.params.lazy', 'transition.outro.wait'],
	description: 'The parameters of an outro may read a $derived of the removed component that was never read before; the outro plays with its value and the content is then removed',
	kind: 'runtime',
	html: '<button>in</button><button>out</button>',

	test({ target, assert, flushSync, raf }) {
		const [show, hide] = target.querySelectorAll('button');
		show.click();
		flushSync();
		raf.tick(25);
		assert.htmlEqual(target.innerHTML, '<button>in</button><button>out</button><div>hello</div>');
		hide.click();
		flushSync();
		raf.tick(30);
		assert.equal(/** @type {HTMLElement} */ (target.querySelector('div')).style.opacity, '0.5');
		raf.tick(50);
		assert.htmlEqual(target.innerHTML, '<button>in</button><button>out</button>');
	}
});
