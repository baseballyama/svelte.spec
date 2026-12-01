import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.equal'],
	description: 'When an async derived resolves to a value equal to its current value, reactions that depend only on it are not re-run (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		const [two, one] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['parity 0']);

		two.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '2 0');
		assert.deepEqual(logs, ['parity 0']);

		one.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '3 1');
		assert.deepEqual(logs, ['parity 0', 'parity 1']);
	}
});
