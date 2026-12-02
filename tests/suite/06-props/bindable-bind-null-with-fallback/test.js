import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bind-undefined', 'bindable.bound.write', 'props.fallback.undefined'],
	description: 'Boundary: binding null to a bindable prop with a fallback is allowed; null is the value, not the fallback, and writes go back to the parent',
	kind: 'runtime',
	html: '<button>null</button><p>null</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>child</button><p>child</p>');
	}
});
