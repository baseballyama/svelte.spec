import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.concurrent'],
	description: "An await expression that does not read an async const tag of the same fragment starts without waiting for it (expected failure: the reference starts it after the constant has settled)",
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
		assert.deepEqual(logs, ['const(1)', 'other(2)']);

		await settle('other(2)', 'o');
		assert.equal(target.textContent.trim(), '');
		await settle('const(1)', 'c');
		assert.htmlEqual(target.innerHTML, '<b>c</b> <b>o</b>');
	}
});
