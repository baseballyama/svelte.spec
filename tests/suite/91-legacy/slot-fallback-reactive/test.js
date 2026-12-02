import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.fallback'],
	description: 'Fallback content is evaluated in the scope of the child and updates with its state (ported from runtime-legacy/component-slot-fallback-5)',
	kind: 'runtime',
	html: '<button>Click Me</button><div>Icon B L</div>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Click Me</button><div>Icon A L</div>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Click Me</button><div>Icon B L</div>');
	}
});
