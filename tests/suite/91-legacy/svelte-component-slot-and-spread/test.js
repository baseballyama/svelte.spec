import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.render', 'legacy.slot.named'],
	description: 'svelte:component passes spread props and named and default slot content to its instance (ported from runtime-legacy/dynamic-component-slot and dynamic-component-spread-props)',
	kind: 'runtime',
	html: '<div>1 2 <i slot="x">named</i><b>default</b></div><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>3 4 <i slot="x">named</i><b>default</b></div><button>x</button>');
	}
});
