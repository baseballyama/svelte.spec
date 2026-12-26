import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.has","state.proxy.set-notify","state.proxy.delete"],
	description: "A reaction that read or tested an accessor, non-writable or inherited property that has no source does not depend on it: deleting or defining it does not re-run the reaction (client only: the server does not create state proxies)",
	kind: "runtime",
	modes: ["client"],
	test({ module, assert }) {
		assert.deepEqual(module.run(), [
			['acc true', 'fixed true', 'inherited function', 'inherited in true'],
			[],
			false,
			false,
			1,
			false
		]);
	}
});
