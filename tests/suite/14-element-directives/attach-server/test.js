import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.server"],
	description: "Server rendering does not evaluate attachment expressions nor call attachments, and passes no attachment property to components",
	kind: 'runtime',
	html: '<div>content</div><p></p>',
	test({ assert, logs }) {
		assert.deepEqual(
			[...logs].map(String).sort(),
			['called component', 'called element', 'evaluated component', 'evaluated element', 'symbols,1']
		);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['symbols', 0]]);
	}
});
