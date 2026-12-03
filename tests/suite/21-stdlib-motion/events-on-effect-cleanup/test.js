import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.events.on.listener","lib.events.on.remove"],
	description: "The function returned by on, used as an effect teardown, removes a window listener when the effect re-runs, and the effect adds it again",
	html: "<button>toggle</button><p>0</p>",
	kind: "runtime",
	test({ assert, target, flushSync, window }) {
		const p = target.querySelector('p');
		const fire = () => {
			window.dispatchEvent(new window.Event('custom-event'));
			flushSync();
		};
		fire();
		assert.equal(p.textContent, '1');
		target.querySelector('button').click();
		flushSync();
		fire();
		assert.equal(p.textContent, '1');
		target.querySelector('button').click();
		flushSync();
		fire();
		assert.equal(p.textContent, '2');
	},
});
