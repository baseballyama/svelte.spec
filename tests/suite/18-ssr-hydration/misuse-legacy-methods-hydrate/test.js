import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.misuse.legacy-methods'],
	description: 'In development mode, the exports object returned by mount or hydrate and that of a child instance obtained with bind:this have $set, $on and $destroy, and calling $set on the child throws component_api_changed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<p>child</p>',
	runtimeError: 'component_api_changed',
	test({ instance, assert }) {
		for (const k of ['$set', '$on', '$destroy']) assert.equal(typeof instance[k], 'function');
		const c = instance.child();
		for (const k of ['$set', '$on', '$destroy']) assert.equal(typeof c[k], 'function');
		assert.equal(c.f(), 1);
		c.$set({});
	}
});
