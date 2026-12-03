import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/if-transition-undefined
export default defineTest({
	spec: ['transition.config.defaults', 'transition.run.intro-initial-state'],
	description: 'A transition function returning undefined gives an immediate transition; a later transition of a new element evaluates the parameters again and applies the initial state of its intro',
	kind: 'runtime',
	html: '<button>show</button><button>animate</button>',

	test({ target, assert, flushSync, raf }) {
		const [show, animate] = target.querySelectorAll('button');
		show.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><button>animate</button><h1>Hello</h1>');
		show.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><button>animate</button>');
		animate.click();
		flushSync();
		show.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>show</button><button>animate</button><h1 style="opacity: 0;">Hello</h1>');
		raf.tick(100);
		assert.htmlEqual(target.innerHTML, '<button>show</button><button>animate</button><h1>Hello</h1>');
	}
});
