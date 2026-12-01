import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.server"],
	description: "The injected style sheet comes after the other head content",
	kind: 'runtime',

	testServer({ head, assert }) {
		const style = head.indexOf('<style');
		assert.ok(style > head.indexOf('<title'));
		assert.ok(style > head.indexOf('<meta'));
	}
});
