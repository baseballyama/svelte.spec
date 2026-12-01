import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.after-blockers'],
	description: 'Bindings whose expression reads state declared after a top-level await are set up once the await has resolved: the inputs get the bound value and bind:this assigns the element',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<div>false</div><input value="value" /><input value="value" />',

	async test({ target, assert, tick, logs }) {
		await tick();
		const [a, b] = target.querySelectorAll('input');
		assert.equal(a.value, 'value');
		assert.equal(b.value, 'value');
		assert.equal(target.querySelector('div').textContent, 'true');
		assert.deepEqual(logs.at(-1), [true, 'value']);
	}
});
