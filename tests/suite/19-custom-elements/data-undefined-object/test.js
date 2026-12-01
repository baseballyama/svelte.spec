import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.undefined-object"],
	description: "On a custom element that is not defined, an object or array value is assigned to the property of the same name (client only: the server serializes attributes)",
	kind: 'runtime',
	modes: ['client'],
	html: '<ce-t-data-undefined-object></ce-t-data-undefined-object>',

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-undefined-object');
		assert.deepEqual(el.list, [1, 2]);
		assert.deepEqual(el.obj, { a: 1 });
	}
});
