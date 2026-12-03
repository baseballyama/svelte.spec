import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.server"],
	description: "Server rendering does not evaluate attachment expressions nor call attachments, and passes no attachment property to components",
	kind: 'runtime',
	html: '<div>content</div><p></p>',
	test({ assert, logs }) {
		// how often the attachment expression of an attach tag on a component is evaluated is implementation-defined (Annex E)
		const seen = logs.map(String);
		for (const entry of ['called component', 'called element', 'evaluated component', 'evaluated element', 'symbols,1']) {
			assert.ok(seen.includes(entry), entry);
		}
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['symbols', 0]]);
	}
});
