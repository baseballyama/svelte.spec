import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.special-elements'],
	description: 'In legacy mode, actions on svelte:body, svelte:document and svelte:window receive the body, the document and the window',
	kind: 'runtime',
	html: '<div></div>',
	test({ target, assert, window, document }) {
		document.body.dispatchEvent(new window.MouseEvent('mouseenter'));
		document.dispatchEvent(new window.Event('visibilitychange'));
		window.dispatchEvent(new window.Event('resize'));
		assert.htmlEqual(target.innerHTML, '<div><div class="tooltip">body</div><div class="tooltip">document</div><div class="tooltip">window</div></div>');
	}
});
