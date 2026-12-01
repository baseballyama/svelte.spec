import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.passive"],
	description: "A capture-phase touchstart or touchmove handler in a spread or on svelte:element does not request a passive listener, and a touchstart handler in a spread is delegated to the passive listener of the root",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// client only: the test mounts its own component
	test({ assert, instance, flushSync, document }) {
		/** @type {Array<[string, string, boolean]>} */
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
					element_listeners.push([this.nodeName, type, options?.passive === true]);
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
		assert.deepEqual(element_listeners, [
			['DIV', 'touchstart', false],
			['DIV', 'touchmove', false],
			['P', 'touchstart', false]
		]);
		assert.ok(root_passive.length > 0 && root_passive.every((p) => p === true));
	}
});
