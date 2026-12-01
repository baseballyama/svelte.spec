import { defineTest } from '#harness';

/** Deliver a resize notification for `element` to every mock observer observing it. */
function notify(element) {
	for (const observer of globalThis.__spec_resize_observers) {
		if (observer.targets.has(element)) observer.callback([{ target: element }], observer);
	}
}

export default defineTest({
	spec: ['bind.dimensions.element-size', 'bind.dimensions.unobserve', 'bind.server.omitted'],
	description: 'client*/offset* bindings are written after mount and whenever a border-box resize observer reports the element, reading the element property; the element is unobserved when destroyed (jsdom has no layout: setup.js mocks ResizeObserver)',
	kind: 'runtime',
	ssrHtml: '<div></div><button>hide</button><output>? ? ? ?</output>',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '0 0 0 0');

		const observers = globalThis.__spec_resize_observers.filter((o) => o.targets.has(div));
		assert.ok(observers.length > 0);
		for (const o of observers) assert.equal(o.targets.get(div)?.box, 'border-box');

		for (const [name, value] of [['clientWidth', 10], ['clientHeight', 20], ['offsetWidth', 12], ['offsetHeight', 22]]) {
			Object.defineProperty(div, name, { value, configurable: true });
		}
		notify(div);
		flushSync();
		assert.equal(output.textContent, '10 20 12 22');

		button.click();
		flushSync();
		assert.equal(globalThis.__spec_resize_observers.filter((o) => o.targets.has(div)).length, 0);
	}
});
