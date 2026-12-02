import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix', 'api.render.id-prefix-invalid'],
	description: 'An empty idPrefix produces the same $props.id() values as no prefix; a non-ASCII prefix containing a single hyphen is accepted and starts every value; the prefix also applies to an awaited render; values stay distinct in every case',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const { none, empty, unicode, awaited } = await module.run();
		for (const list of [none, empty, unicode, awaited]) {
			assert.equal(list.length, 3);
			assert.equal(new Set(list).size, 3);
		}
		assert.deepEqual(empty, none);
		for (const id of unicode) assert.ok(id.startsWith('ü日-'), id);
		for (const id of awaited) assert.ok(id.startsWith('aw'), id);
	}
});
