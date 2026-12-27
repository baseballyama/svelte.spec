import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.boolean-string'],
	description: 'On an element with a spread attribute, the empty String makes selected and autofocus present, for a spread property and for an attribute of the element',
	kind: 'runtime',
	html: '<select><option>a</option><option selected="">b</option></select><select><option>a</option><option selected="">b</option></select><input autofocus=""><input autofocus="">',
	test: ({ target, assert }) => {
		assert.deepEqual([...target.querySelectorAll('option')].map((o) => o.defaultSelected), [false, true, false, true]);
	}
});
