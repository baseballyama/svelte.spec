import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.redispatch', 'event.delegate.shadow-root'],
	description: 'An event that reached the document unstopped runs the delegated handlers again when the same object is dispatched again, in an open and in a closed shadow root (client only: the test mounts components)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ target, assert, logs, window, document, instance, flushSync }) {
		for (const mode of ['open', 'closed']) {
			const host = document.createElement('p');
			target.querySelector('div').append(host);
			const root = host.attachShadow({ mode });
			const off = instance.add(root);
			flushSync();
			const event = new window.Event('click', { bubbles: true, composed: true });
			root.querySelector('button').dispatchEvent(event);
			root.querySelector('button').dispatchEvent(event);
			assert.deepEqual(logs.splice(0), ['inner', 'host', 'inner', 'host'], mode);
			off();
			host.remove();
		}
	}
});
