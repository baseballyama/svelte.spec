import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix'],
	description: 'With idPrefix, every $props.id() value of the render starts with the prefix and the values stay distinct',
	kind: 'runtime',
	modes: ['server'],
	testServer({ module, assert }) {
		const html = module.body({ idPrefix: 'app' });
		const ids = [...html.matchAll(/ id="([^"]*)"/g)].map((m) => m[1]);
		assert.equal(ids.length, 3);
		for (const id of ids) assert.ok(id.startsWith('app'), id);
		assert.equal(new Set(ids).size, 3);
	}
});
