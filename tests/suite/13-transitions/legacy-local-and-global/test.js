import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-local-and-global, transition-js-local, transition-js-local-nested-if and transition-js-nested-if
export default defineTest({
	spec: ['transition.modifier.local', 'transition.modifier.global', 'transition.intro.local', 'transition.intro.global', 'transition.outro.local', 'transition.outro.global'],
	description: 'In legacy mode transitions are local by default: when the outer block changes only the global transition plays; when the inner block changes both play',
	kind: 'runtime',
	html: '<button>x</button><button>y</button>',

	test({ target, assert, flushSync, raf }) {
		const [x, y] = target.querySelectorAll('button');
		const click = (/** @type {HTMLElement} */ b) => {
			b.click();
			flushSync();
		};
		click(x);
		let [local, global] = target.querySelectorAll('div');
		raf.tick(50);
		assert.equal(local.dataset.t, undefined);
		assert.equal(global.dataset.t, '0.5');
		raf.tick(100);
		click(x);
		raf.tick(150);
		assert.equal(local.dataset.t, undefined);
		assert.equal(global.dataset.t, '0.5');
		raf.tick(200);
		assert.htmlEqual(target.innerHTML, '<button>x</button><button>y</button>');

		click(y);
		click(x);
		click(y);
		[local, global] = target.querySelectorAll('div');
		raf.tick(250);
		assert.equal(local.dataset.t, '0.5');
		assert.equal(global.dataset.t, '0.5');
		raf.tick(300);
		click(y);
		raf.tick(320);
		assert.equal(local.dataset.t, '0.8');
		assert.equal(global.dataset.t, '0.8');
		raf.tick(400);
		assert.htmlEqual(target.innerHTML, '<button>x</button><button>y</button>');
	}
});
