import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.runes-mode'],
	description: 'on: directives on components are accepted in runes mode without a warning and listen to component events',
	kind: 'runtime',
	warnings: [],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
