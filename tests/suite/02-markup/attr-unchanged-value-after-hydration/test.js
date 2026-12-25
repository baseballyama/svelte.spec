import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.update'],
	description: "After hydration, as after a client mount, the unchanged value and checked attributes of an input are not applied again when only another attribute of the element changes, so what the user entered is kept (client and hydrate only: about an update)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, flushSync, tick, assert }) {
		const [text, checkbox] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		await tick();
		assert.equal(text.value, 'initial');
		assert.equal(checkbox.checked, true);
		text.value = 'typed';
		checkbox.checked = false;
		button.click();
		flushSync();
		assert.equal(text.title, '1');
		assert.equal(text.value, 'typed');
		assert.equal(checkbox.checked, false);
	}
});
