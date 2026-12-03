import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'An assignment in a nested function of an instance-script function updates the instance binding even when a loop of that function declares a binding of the same name (ported from runtime-legacy/instrumentation-script-loop-scope)',
	kind: 'runtime',
	html: '<button>foo</button><p>x: 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>foo</button><p>x: 42</p>');
	}
});
