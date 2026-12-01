import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.name.scope"],
	description: "The action name resolves in the scope of the element: an each context, a {@const} or a snippet parameter shadows an outer binding",
	kind: 'runtime',
	html: '<div></div><p></p><i></i><span></span>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [['outer', 'DIV'], ['each', 'P'], ['const', 'I'], ['snippet', 'SPAN']]);
	}
});
