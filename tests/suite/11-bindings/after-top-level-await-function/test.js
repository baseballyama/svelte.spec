import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.after-blockers'],
	description: 'In async mode, component bindings, function bindings and bind:this that read a variable declared after a top-level await are set up after it, and read its value (from the Svelte test async-binding-after-await)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: 'value value <div>false</div> <input value="value" /> <input value="value" />',

	async test({ target, assert, tick, logs }) {
		await tick();
		assert.htmlEqual(target.innerHTML, 'value value <div>true</div> <input /> <input />');
		const [a, b] = target.querySelectorAll('input');
		assert.deepEqual([a.value, b.value], ['value', 'value']);
		assert.deepEqual(logs, [[false, 'value'], [true, 'value']]);
	}
});
