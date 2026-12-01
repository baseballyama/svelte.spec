import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.prevent-default'],
	description: 'The preventDefault modifier calls preventDefault on the event before the handler runs',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		target.querySelector('a').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'true');
	}
});
