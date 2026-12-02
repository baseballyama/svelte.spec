import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment'],
	description: 'An assignment in a nested function of a template handler updates the instance binding, while a shadowing loop variable of the same name is not legacy state (ported from runtime-legacy/instrumentation-template-loop-scope)',
	kind: 'runtime',
	html: '<button>foo</button><p>x: 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>foo</button><p>x: 42</p>');
	}
});
