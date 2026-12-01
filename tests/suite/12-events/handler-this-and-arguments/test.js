import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.this-and-arguments","event.delegate.this"],
	description: "Handlers are called with the element as this and the event as the only argument",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		b.click();
		assert.deepEqual(logs, [['delegated', 'BUTTON', 1, 'click'], ['direct', 'P', 1, 'ping'], ['method', 'BUTTON']]);
	}
});
