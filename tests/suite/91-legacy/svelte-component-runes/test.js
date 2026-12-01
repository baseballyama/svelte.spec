import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.switch', 'legacy.svelte-component.deprecated'],
	description: 'svelte:component works in runes mode',
	kind: 'runtime',
	warnings: ['svelte_component_deprecated'],
	html: '<p>A</p><button>swap</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>B</p><button>swap</button>');
	}
});
