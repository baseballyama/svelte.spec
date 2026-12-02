import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-if
export default defineTest({
	spec: ['transition.outro.wait'],
	description: 'A change of state that keeps the condition of a block falsy while its branch is outroing does not affect the outro; the content is removed when it finishes',
	kind: 'runtime',
	html: '<button>toggle x</button><button>toggle y</button><p>hello</p>',

	test({ target, assert, flushSync, raf }) {
		const [x, y] = target.querySelectorAll('button');
		y.click();
		flushSync();
		raf.tick(50);
		assert.htmlEqual(target.innerHTML, '<button>toggle x</button><button>toggle y</button><p foo="0.5">hello</p>');
		x.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle x</button><button>toggle y</button><p foo="0.5">hello</p>');
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>toggle x</button><button>toggle y</button>');
	}
});
