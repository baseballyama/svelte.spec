import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.shadow-root', 'event.attach.delegated'],
	description: 'A component mounted into a ShadowRoot runs its delegated handlers for a non-composed bubbling event (which never reaches the document) and for a composed one, once each; only the composed event reaches the delegated handler of the outer application. Client and hydrate only: the shadow root is created in an effect.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		flushSync();
		const host = target.querySelector('div > div');
		const button = host.shadowRoot.querySelector('button');
		button.dispatchEvent(new window.Event('click', { bubbles: true }));
		assert.deepEqual(logs, ['inner button', 'inner div']);
		logs.length = 0;
		button.dispatchEvent(new window.Event('click', { bubbles: true, composed: true }));
		assert.deepEqual(logs, ['inner button', 'inner div', 'host div']);
	}
});
