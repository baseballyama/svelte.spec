import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slots-object'],
	description: 'A default slot whose content is an if block is filled even when the block renders nothing',
	kind: 'runtime',
	html: '<p>yes</p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>yes</p> x <button>x</button>');
	}
});
