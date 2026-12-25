import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.path-order", "event.delegate.redispatch"],
	description: "An event object whose propagation was stopped, dispatched again into another delegation root, runs each handler at most once (reference defect: runs the target handler twice)",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// client only: the test mounts a second application
	test({ target, assert, logs, window, document, instance, flushSync }) {
		const container = document.createElement('div');
		document.body.appendChild(container);
		const off = instance.mountInner(container);
		flushSync();
		try {
			const event = new window.MouseEvent('click', { bubbles: true });
			target.querySelector('button').dispatchEvent(event);
			container.querySelector('button').dispatchEvent(event);
			assert.equal(logs[0], 'a');
			// whether the handler of b runs is implementation-defined, but it runs at most once
			assert.ok(logs.length === 1 || (logs.length === 2 && logs[1] === 'b'), `logged ${logs}`);
		} finally {
			off();
			container.remove();
		}
	}
});
