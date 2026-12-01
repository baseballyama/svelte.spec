import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.runes-mode', 'legacy.on.deprecated'],
	description: 'An on: directive on an element in runes mode works and is warned about with event_directive_deprecated',
	kind: 'runtime',
	warnings: ['event_directive_deprecated'],
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
