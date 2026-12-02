import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.bound.write', 'bindable.bound.read'],
	description: 'A bindable prop bound to a (nested) member of a store subscription writes back to the store, without runtime warnings in development mode (adapted from runtime-runes/binding-property-store)',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],
	html: '<button>0</button><button>10</button><p>0 10</p>',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>11</button><p>1 11</p>');
	}
});
