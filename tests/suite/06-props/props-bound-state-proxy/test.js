import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.bound.state-proxy', 'bindable.bound.write'],
	description: 'When the props object passed to mount is a state proxy, assigning a bindable prop it has writes through; a key it lacks stays local (no server mode: mount is client-only)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		flushSync();
		const [first] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'parent undefined false');
		first.click();
		flushSync();
		assert.htmlEqual(first.outerHTML, '<button>child child</button>');
		assert.htmlEqual(output.innerHTML, 'child undefined false');
	}
});
