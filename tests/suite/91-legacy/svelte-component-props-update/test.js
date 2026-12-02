import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.render', 'legacy.svelte-component.switch'],
	description: 'When the component expression changes, the new instance gets the current props; while it keeps its value, prop changes update the existing instance (ported from runtime-legacy/dynamic-component-update-existing-instance)',
	kind: 'runtime',
	html: '<p>Bar 0</p><button>inc</button>',
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>Foo 1</p><button>inc</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>Foo 2</p><button>inc</button>');
		assert.deepEqual(logs, ['create Bar', 'create Foo']);
	}
});
