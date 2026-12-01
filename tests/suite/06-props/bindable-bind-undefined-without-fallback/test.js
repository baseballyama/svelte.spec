import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bind-undefined', 'bindable.bound.write'],
	description: 'Binding undefined to a bindable prop without a fallback is allowed',
	kind: 'runtime',
	html: '<button>undefined</button><p>undefined</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><p>set</p>');
	}
});
