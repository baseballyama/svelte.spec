import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.after-attributes', 'bind.runtime.spread'],
	description:
		'A binding is set up after the attributes of its element also when only the attributes read a variable that a step of the instance script declares: the bound value wins over the one of the spread attribute (client only: the server renders the value of the binding)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick }) {
		await tick();
		await new Promise((f) => setTimeout(f));
		await tick();
		const input = target.querySelector('input');
		assert.equal(input.title, 't');
		assert.equal(input.value, 'bound');
	}
});
