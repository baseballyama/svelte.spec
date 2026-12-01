import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.server'],
	description: 'Server rendering ignores transition and animate directives: no output, no evaluation of their functions or parameters',
	kind: 'ssr',
	html: '<p></p><div></div><ul><li>1</li><li>2</li></ul>',

	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
