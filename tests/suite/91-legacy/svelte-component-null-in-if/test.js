import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.falsy'],
	description: 'A svelte:component with a null value can be created and destroyed inside an if block (ported from runtime-legacy/dynamic-component-nulled-out-intro)',
	kind: 'runtime',
	html: '<button>toggle</button>',
	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>shown</p><button>toggle</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
