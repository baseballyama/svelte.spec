import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.passive"],
	description: "A capture-phase touchstart handler in a spread is passive (reference defect: it is not)",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// client only: the test mounts its own component
	test({ assert, instance, flushSync, document }) {
		/** @type {unknown[]} */
		const passive = [];
		const proto = EventTarget.prototype;
		const original = proto.addEventListener;
		const container = document.createElement('div');
		document.body.appendChild(container);
		proto.addEventListener = function (type, listener, options) {
			if (type === 'touchstart' && this.nodeName === 'DIV' && this !== container) passive.push(options?.passive);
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
		assert.deepEqual(passive, [true]);
	}
});
