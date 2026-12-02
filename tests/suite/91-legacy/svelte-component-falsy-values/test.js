import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.falsy'],
	description: 'svelte:component renders nothing for false, 0, the empty string, null and undefined, and renders an instance when the value later becomes a component (ported from runtime-legacy/dynamic-component-in-if-initial-falsy)',
	kind: 'runtime',
	html: '<button>toggle</button>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>A</p><button>toggle</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
