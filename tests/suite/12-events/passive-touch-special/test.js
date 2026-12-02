import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.passive'],
	description: 'The managed listeners of ontouchstart and ontouchmove on svelte:window, svelte:document and svelte:body request passive: true; ontouchend does not',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	// client only: the test mounts its own component
	async test({ assert, instance, flushSync, document, window }) {
		/** @type {Array<[string, string, unknown]>} */
		const calls = [];
		const proto = window.EventTarget.prototype;
		const original = proto.addEventListener;
		const container = document.createElement('div');
		document.body.appendChild(container);
		proto.addEventListener = function (type, listener, options) {
			if (type.startsWith('touch')) {
				const where = this === window ? 'window' : this === document ? 'document' : this === document.body ? 'body' : 'other';
				calls.push([where, type, typeof options === 'object' ? options?.passive : undefined]);
			}
			return original.call(this, type, listener, options);
		};
		let off;
		try {
			off = instance.mountChild(container);
			flushSync();
			await Promise.resolve();
			flushSync();
		} finally {
			proto.addEventListener = original;
		}
		const has = (where, type, passive) => calls.some((c) => c[0] === where && c[1] === type && c[2] === passive);
		assert.ok(has('window', 'touchstart', true), 'window touchstart is passive');
		assert.ok(has('document', 'touchmove', true), 'document touchmove is passive');
		assert.ok(has('body', 'touchstart', true), 'body touchstart is passive');
		assert.ok(calls.some((c) => c[0] === 'window' && c[1] === 'touchend' && c[2] !== true), 'window touchend is not passive');
		off();
		container.remove();
	}
});
