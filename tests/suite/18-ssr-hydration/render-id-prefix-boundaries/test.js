import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.id-prefix', 'api.render.id-prefix-invalid'],
	description: 'An empty idPrefix is accepted and $props.id() values stay distinct (whether they equal those of a render without a prefix is implementation-defined); a non-ASCII prefix containing a single hyphen is accepted and starts every value; the prefix also applies to an awaited render; values stay distinct in every case',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		// the bodies are parsed, not matched as text
		const ids = (html) => {
			const template = document.createElement('template');
			template.innerHTML = html;
			return [...template.content.querySelectorAll('[id]')].map((e) => e.id);
		};
		const bodies = await module.run();
		const [none, empty, unicode, awaited] = [bodies.none, bodies.empty, bodies.unicode, bodies.awaited].map(ids);
		for (const list of [none, empty, unicode, awaited]) {
			assert.equal(list.length, 3);
			assert.equal(new Set(list).size, 3);
		}
		for (const id of unicode) assert.ok(id.startsWith('ü日-'), id);
		for (const id of awaited) assert.ok(id.startsWith('aw'), id);
	}
});
