import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.modifiers"],
	description: "Modifiers of a use: directive are ignored",
	kind: 'runtime',
	html: '<div></div><p></p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, [['a', 'DIV', 1], ['a', 'P', undefined]]);
	}
});
