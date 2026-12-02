import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bind-undefined', 'props.fallback.reapply'],
	description: 'props_invalid_value is only checked when the child is instantiated: a bound value that later becomes undefined makes the prop read its fallback, without an error',
	kind: 'runtime',
	html: '<button>clear</button><p>given</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><p>fallback</p>');
	}
});
