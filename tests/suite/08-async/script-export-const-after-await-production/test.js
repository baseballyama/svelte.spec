import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.exports'],
	description: 'A constant exported by a script step is available on the component instance once the step has run, in production mode (client only: the instance is the result of mount)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: false, experimental: { async: true } },
	async test({ target, assert, tick, module }) {
		const instance = module.mount(module.Component, { target });
		assert.equal(instance.before, 1);
		await tick();
		await new Promise((r) => setTimeout(r, 0));
		assert.equal(instance.value, 5);
	}
});
