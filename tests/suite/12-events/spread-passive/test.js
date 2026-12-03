import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.passive"],
	description: "A capture-phase touchstart or touchmove handler in a spread or on svelte:element does not request a passive listener, and a touchstart handler in a spread is delegated to the passive listener of the root",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// client only: the test mounts its own component
	test({ assert, instance, flushSync, document }) {
		/** @type {Array<{ node: string, type: string, capture: boolean, passive: unknown }>} */
		const element_listeners = [];
		/** @type {unknown[]} */
		const root_passive = [];
		const proto = EventTarget.prototype;
		const original = proto.addEventListener;
		const container = document.createElement('div');
		document.body.appendChild(container);
		proto.addEventListener = function (type, listener, options) {
			if (type === 'touchstart' || type === 'touchmove') {
				if (this === container) root_passive.push(options?.passive);
				else if (this.nodeName === 'DIV' || this.nodeName === 'P') {
					const capture = typeof options === 'boolean' ? options : options?.capture === true;
					const passive = typeof options === 'object' && options !== null ? options.passive : undefined;
					element_listeners.push({ node: this.nodeName, type, capture, passive });
				}
			}
			return original.call(this, type, listener, options);
		};
		let off;
		try {
			off = instance.mountChild(container);
			flushSync();
		} finally {
			proto.addEventListener = original;
		}
		off();
		container.remove();
		// Neither the number nor the order of the listeners is specified; only that the capture-phase
		// handlers are run by a listener on the element and that none requests passive: true.
		for (const l of element_listeners) {
			assert.notEqual(l.passive, true, `${l.node} ${l.type} listener requested passive: true`);
		}
		const capture_listeners = new Set(
			element_listeners.filter((l) => l.capture).map((l) => `${l.node} ${l.type}`)
		);
		assert.deepEqual([...capture_listeners].sort(), ['DIV touchmove', 'DIV touchstart', 'P touchstart']);
		assert.ok(root_passive.length > 0 && root_passive.every((p) => p === true));
	}
});
