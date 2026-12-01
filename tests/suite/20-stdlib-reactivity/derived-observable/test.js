import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.store.subscribe-to-store"],
	description: "derived and get accept a store whose subscribe returns an object with an unsubscribe method",
	kind: "runtime",

	test({ module: m, assert }) {
		const log = [];
		const obs = {
			subscribe(fn) {
				fn(42);
				return {
					unsubscribe() {
						log.push(this === sub ? 'unsubscribe' : 'bad this');
					}
				};
			}
		};
		let sub;
		const orig = obs.subscribe;
		obs.subscribe = (fn) => (sub = orig(fn));
		assert.equal(m.get(obs), 42);
		assert.equal(m.get(m.derived(obs, (v) => v + 1)), 43);
		assert.deepEqual(log, ['unsubscribe', 'unsubscribe']);
	}
});
