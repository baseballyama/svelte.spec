import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.concurrent'],
	description: "An await expression that does not read the binding of a top-level await starts without waiting for it (expected failure: the reference starts it after the script has resumed)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, logs, tick, instance }) {
		const settled = async () => {
			for (let i = 0; i < 8; i++) await tick();
		};
		const settle = async (key, value) => {
			instance.settle(key, value);
			await settled();
		};
		await settled();
		assert.deepEqual(logs, ['script', 'other']);

		await settle('other', 'o');
		assert.equal(target.textContent.trim(), '');
		await settle('script', 's');
		assert.htmlEqual(target.innerHTML, '<b>s</b> <b>o</b>');
	}
});
