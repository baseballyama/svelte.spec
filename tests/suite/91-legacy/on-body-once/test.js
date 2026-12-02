import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.special-elements', 'legacy.on.modifier.once'],
	description: 'The once modifier applies to on: directives on svelte:body (ported from runtime-legacy/event-handler-modifier-body-once)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0</p>',
	test({ target, assert, flushSync, window }) {
		document.body.dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		document.body.dispatchEvent(new window.MouseEvent('click', { bubbles: true }));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p>');
	}
});
