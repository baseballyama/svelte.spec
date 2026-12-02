import { defineTest } from '#harness';

const buttons = '<button>hide</button><button>props</button><button>show</button>';

// ported from svelte/tests/runtime-legacy/samples/transition-js-slot-2, -3, -4-cancelled, -5-cancelled-overflow, -6-spread-cancelled, -7-spread-cancelled-overflow, transition-js-slot-fallback and transition-js-dynamic-if-block-bidi
export default defineTest({
	spec: ['transition.outro.resume', 'transition.reverse.outro-to-intro', 'reactivity.effect.paused-not-run', 'reactivity.effect.resume'],
	description: 'Content being removed is not updated while its outro runs, even when state it reads changes; when it is selected again during the outro it is kept and brought up to date',
	kind: 'runtime',
	html: buttons + '<p>outside Foo Foo Foo</p><div>inside Foo Foo Foo</div>',

	test({ target, assert, flushSync, raf }) {
		const [hide, props, show] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		const div = /** @type {HTMLElement} */ (target.querySelector('div'));
		assert.htmlEqual(target.innerHTML, buttons + '<p>outside Bar Foo Bar</p><div>inside Foo Foo Foo</div>');
		raf.tick(50);
		assert.equal(div.dataset.t, '0.5');
		props.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, buttons + '<p>outside Bar Bar Bar</p><div data-t="0.5">inside Foo Foo Foo</div>');
		show.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, buttons + '<p>outside Bar Bar Bar</p><div data-t="0.5">inside Bar Bar Bar</div>');
		assert.equal(target.querySelector('div'), div);
		raf.tick(75);
		assert.equal(div.dataset.t, '0.75');
		raf.tick(100);
		assert.equal(div.dataset.t, '1');
	}
});
