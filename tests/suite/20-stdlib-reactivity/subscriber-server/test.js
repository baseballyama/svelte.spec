import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.subscriber.server"],
	description: "In the server variant subscribe never calls start",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.equal(typeof m.createSubscriber(() => {}), 'function');
	},

	testServer({ module: m, assert }) {
		let starts = 0;
		const subscribe = m.createSubscriber(() => {
			starts++;
		});
		assert.equal(subscribe(), undefined);
		assert.equal(m.inDerived(() => subscribe())(), undefined);
		assert.equal(starts, 0);
	}
});
