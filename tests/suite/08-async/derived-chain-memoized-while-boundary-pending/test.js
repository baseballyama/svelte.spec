import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.memo'],
	description: 'While the content of a boundary is pending, a chain of deriveds that is read outside a reaction and then by the template is evaluated once per derived (not on the server, where the promise never settles)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	props: { promise: new Promise(() => {}) },

	async test({ assert, target, tick, instance }) {
		await tick();
		instance.mountRow();
		await tick();
		assert.htmlEqual(target.innerHTML, '<i>pending</i><p>4 4</p>');
		assert.equal(instance.runs(), 4);
	}
});
