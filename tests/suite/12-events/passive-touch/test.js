import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.passive"],
	description: "touchstart and touchmove listeners are passive: managed listeners request passive, delegation roots listen passively",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// client only: the test mounts its own component
	test({ assert, instance, flushSync, document }) {
		/** @type {Array<[string, string, unknown, unknown]>} */
		const calls = [];
		const proto = EventTarget.prototype;
		const original = proto.addEventListener;
		const container = document.createElement('div');
		document.body.appendChild(container);
		proto.addEventListener = function (type, listener, options) {
			if (type.startsWith('touch')) {
				const where = this === container ? 'root' : this === document ? 'document' : this.nodeName;
				calls.push([where, type, options?.capture ?? false, options?.passive]);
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
		const has = (where, type, capture, passive) =>
			calls.some((c) => c[0] === where && c[1] === type && !!c[2] === capture && c[3] === passive);
		assert.ok(has('root', 'touchstart', false, true), 'root touchstart listener is passive');
		assert.ok(has('root', 'touchmove', false, true), 'root touchmove listener is passive');
		assert.ok(has('DIV', 'touchstart', true, true), 'ontouchstartcapture is passive');
		assert.ok(has('DIV', 'touchmove', true, true), 'ontouchmovecapture is passive');
		assert.ok(calls.some((c) => c[0] === 'DIV' && c[1] === 'touchend' && c[3] !== true), 'ontouchendcapture is not passive');
		off();
		container.remove();
	}
});
