import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.listener"],
	description: "on adds a listener to any EventTarget and calls the handler with the event as its only argument and the target as this (client only: uses DOM events)",
	modes: ["client"],
	kind: "runtime",
	test({ module, assert, window, document }) {
		const targets = [document.createElement('div'), window, document, new window.EventTarget()];
		document.body.append(targets[0]);
		for (const target of targets) {
			const calls = [];
			const off = module.on(target, 'custom', function (...args) {
				calls.push([this, args]);
			});
			assert.equal(typeof off, 'function');
			const event = new window.Event('custom');
			target.dispatchEvent(event);
			assert.equal(calls.length, 1);
			assert.equal(calls[0][0], target);
			assert.equal(calls[0][1].length, 1);
			assert.equal(calls[0][1][0], event);
			off();
		}
		targets[0].remove();
	},
});
