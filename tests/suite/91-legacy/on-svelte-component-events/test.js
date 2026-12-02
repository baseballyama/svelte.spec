import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.component', 'legacy.svelte-component.switch'],
	description: 'An on: directive on svelte:component listens to the events of each instance it creates (ported from runtime-legacy/dynamic-component-events)',
	kind: 'runtime',
	html: '<button>select foo</button><button>swap</button><p></p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'foo');
		target.querySelectorAll('button')[1].click();
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>select bar</button><button>swap</button><p>bar</p>');
	}
});
