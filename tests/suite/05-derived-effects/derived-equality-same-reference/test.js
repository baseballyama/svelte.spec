import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.equality"],
	description: "A derived re-evaluated to the same object reference is not changed; null and undefined are not strictly equal, so a derived going from null to undefined is changed",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ assert, target, logs, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.deepEqual(logs, [['d', 1], ['e', null], ['e', undefined]]);
	}
});
