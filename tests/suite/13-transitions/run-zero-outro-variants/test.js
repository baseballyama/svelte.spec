import { defineTest } from '#harness';

// ported from svelte/tests/runtime-runes/samples/transition-zero-duration-outro
export default defineTest({
	spec: ['transition.run.zero', 'transition.run.fill', 'transition.run.delay', 'transition.inout.restart', 'transition.outro.wait'],
	description: 'Outros with zero duration apply css(0, 1) and tick(0, 1) at once (after the delay if any) and keep those styles until the unit is removed; selecting the unit again aborts them and resets tick to (1, 0)',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const toggle = () => {
			button.click();
			flushSync();
		};
		assert.htmlEqual(output.innerHTML, '<p>fade</p><p>immediate</p><p>delayed</p><p>tick</p>');

		toggle();
		assert.htmlEqual(output.innerHTML, '<p style="opacity: 1;">fade</p><p style="opacity: 0;">immediate</p><p>delayed</p><p data-t="0">tick</p>');
		raf.tick(100);
		assert.htmlEqual(output.innerHTML, '<p style="opacity: 0.9;">fade</p><p style="opacity: 0;">immediate</p><p style="opacity: 0;">delayed</p><p data-t="0">tick</p>');

		toggle();
		assert.htmlEqual(output.innerHTML, '<p>fade</p><p>immediate</p><p>delayed</p><p data-t="1">tick</p>');

		toggle();
		assert.htmlEqual(output.innerHTML, '<p style="opacity: 1;">fade</p><p style="opacity: 0;">immediate</p><p>delayed</p><p data-t="0">tick</p>');
		raf.tick(1100);
		assert.htmlEqual(output.innerHTML, '');
	}
});
