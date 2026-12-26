import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.server.omitted'],
	description: 'Server rendering does not evaluate the event attributes of a select element with a value attribute, bind:value or a spread attribute, nor those of an option element',
	kind: 'ssr',
	compileOptions: { runes: true },
	html: '<select><option value="a" selected="">A</option></select><select><option selected="">a</option></select><select title="t"><option title="o">a</option></select>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
