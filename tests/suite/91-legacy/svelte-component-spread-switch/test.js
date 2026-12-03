import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.switch', 'legacy.svelte-component.render'],
	description: 'The new instance created by svelte:component receives the current spread and named props (ported from runtime-legacy/dynamic-component-spread-props)',
	kind: 'runtime',
	html: '<p>value(1) = 1</p><p>foo=bar</p><p>typeof cb=function</p><button>toggle</button>',
	test({ target, assert, flushSync }) {
		const b = target.querySelector('button');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>value(2) = 2</p><p>foo=bar</p><p>typeof cb=function</p><button>toggle</button>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>value(1) = 1</p><p>foo=bar</p><p>typeof cb=function</p><button>toggle</button>');
	}
});
