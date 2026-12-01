import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.event-target"],
	description: "An EventTarget is returned as is without a warning (development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	ssrHtml: '<p>?</p>',

	test({ target, assert }) {
		assert.htmlEqual(target.innerHTML, '<p>true</p>');
	}
});
