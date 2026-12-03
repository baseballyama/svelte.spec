import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.exports', 'async.script.suspend'],
	description: 'Exports declared before the first top-level await are available on the instance returned by mount while the script is still suspended; an export declared after the await is available once that step has run (client only: the server render of a script that waits for a call from the test would not complete)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, instance }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '');
		assert.equal(typeof instance.foo, 'function');
		assert.equal(instance.foo(), 'foo');

		instance.release('bar');
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>bar</p>');
		assert.equal(instance.bar(), 'bar');
	}
});
