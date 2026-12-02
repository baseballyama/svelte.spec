import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/transition-js-each-outro-cancelled
export default defineTest({
	spec: ['transition.outro.local', 'transition.reverse.outro-to-intro', 'transition.intro.local'],
	description: 'When an outer bidirectional transition is reversed, the local transitions of the each items inside it are not played; later removals of items play their local outros',
	kind: 'runtime',
	html: '<button>add</button><button>toggle</button><button>remove 1</button><section></section>',

	test({ target, assert, flushSync, raf }) {
		const [add, toggle, remove] = target.querySelectorAll('button');
		const click = (/** @type {HTMLElement} */ b) => {
			b.click();
			flushSync();
		};
		add.click();
		add.click();
		flushSync();
		raf.tick(0);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>toggle</button><button>remove 1</button><section><div t="0">Thing 1</div><div t="0">Thing 2</div></section>');
		raf.tick(400);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>toggle</button><button>remove 1</button><section><div t="1">Thing 1</div><div t="1">Thing 2</div></section>');
		click(toggle);
		raf.tick(600);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>toggle</button><button>remove 1</button><section t="0.5"><div t="1">Thing 1</div><div t="1">Thing 2</div></section>');
		click(toggle);
		raf.tick(800);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>toggle</button><button>remove 1</button><section t="1"><div t="1">Thing 1</div><div t="1">Thing 2</div></section>');
		click(remove);
		raf.tick(1000);
		assert.equal(/** @type {Element} */ (target.querySelector('div')).getAttribute('t'), '0.5');
		raf.tick(1200);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>toggle</button><button>remove 1</button><section t="1"><div t="1">Thing 2</div></section>');
	}
});
