import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-zero-duration-outro
export default defineTest({
	spec: ['transition.run.zero', 'transition.run.fill', 'transition.run.delay', 'transition.inout.restart', 'transition.outro.wait'],
	description: 'Outros with zero duration apply css(0, 1) and tick(0, 1) at once (after the delay if any) and keep those styles until the unit is removed; selecting the unit again aborts them and resets tick to (1, 0)',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		// the fade outro (duration 1000, delay 0) is not checked right after the request: the point within the
		// frame or task at which a zero-delay run starts is implementation-defined (Annex E)
		const others = () => [...output.children].slice(1).map((p) => p.outerHTML).join('');
		const toggle = () => {
			button.click();
			flushSync();
		};
		assert.htmlEqual(output.innerHTML, '<p>fade</p><p>immediate</p><p>delayed</p><p>tick</p>');

		toggle();
		assert.equal(output.children.length, 4);
		assert.htmlEqual(others(), '<p style="opacity: 0;">immediate</p><p>delayed</p><p data-t="0">tick</p>');
		raf.tick(100);
		assert.htmlEqual(output.innerHTML, '<p style="opacity: 0.9;">fade</p><p style="opacity: 0;">immediate</p><p style="opacity: 0;">delayed</p><p data-t="0">tick</p>');

		toggle();
		assert.htmlEqual(output.innerHTML, '<p>fade</p><p>immediate</p><p>delayed</p><p data-t="1">tick</p>');

		toggle();
		assert.equal(output.children.length, 4);
		assert.htmlEqual(others(), '<p style="opacity: 0;">immediate</p><p>delayed</p><p data-t="0">tick</p>');
		raf.tick(200);
		assert.equal(/** @type {HTMLElement} */ (output.children[0]).style.opacity, '0.9');
		raf.tick(1100);
		assert.htmlEqual(output.innerHTML, '');
	}
});
