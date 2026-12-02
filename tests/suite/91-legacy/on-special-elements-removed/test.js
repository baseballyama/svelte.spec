import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.special-elements'],
	description: 'Listeners added by on: on svelte:window, svelte:document and svelte:body are removed when the component is destroyed and added again when it is re-created',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, window }) {
		const fire = () => document.body.dispatchEvent(new window.KeyboardEvent('keydown', { bubbles: true }));
		fire();
		assert.deepEqual(logs, ['body', 'document', 'window']);
		const button = target.querySelector('button');
		button.click();
		flushSync();
		fire();
		assert.equal(logs.length, 3);
		button.click();
		flushSync();
		fire();
		assert.deepEqual(logs.slice(3), ['body', 'document', 'window']);
	}
});
