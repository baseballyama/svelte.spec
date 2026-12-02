import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.function-readonly', 'bind.dimensions.element-size', 'bind.server.omitted'],
	description: 'A read-only dimension binding written as a function binding with null as getter calls only the setter, after mount and on resize (jsdom has no layout: setup.js mocks ResizeObserver)',
	kind: 'runtime',
	ssrHtml: '<div></div><output>? 0</output>',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, '0 1');
		Object.defineProperty(div, 'clientWidth', { value: 42, configurable: true });
		for (const observer of globalThis.__spec_resize_observers) {
			if (observer.targets.has(div)) observer.callback([{ target: div }], observer);
		}
		flushSync();
		assert.equal(output.textContent, '42 2');
	}
});
