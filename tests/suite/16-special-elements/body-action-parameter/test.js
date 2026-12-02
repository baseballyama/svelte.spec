import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.action'],
	description: 'In legacy mode, an action with a parameter on svelte:body receives document.body and the parameter',
	kind: 'runtime',
	html: '<div></div>',
	test({ target, document, assert }) {
		document.body.dispatchEvent(new window.MouseEvent('mouseenter'));
		assert.htmlEqual(target.innerHTML, '<div><div>Perform an Action</div></div>');
		document.body.dispatchEvent(new window.MouseEvent('mouseleave'));
		assert.htmlEqual(target.innerHTML, '<div></div>');
	}
});
