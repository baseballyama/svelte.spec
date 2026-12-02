import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.no-implementation-warnings'],
	description: 'No runtime warning is emitted while a component for which this document requires none is mounted, updated and unmounted, whatever its code (reference level only)',
	kind: 'runtime',
	level: 'reference',
	compileOptions: { runes: true, dev: true },
	html: '<button>0</button>',
	runtimeWarnings: [],
	test({ target, flushSync, assert }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
