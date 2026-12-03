import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.nullish'],
	description: 'In development mode, when the callee of a non-optional render tag becomes undefined after an update, invalid_snippet is thrown (ported from runtime-runes/snippet-undefined). Client only: the error happens after an update',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>Test</p><button>change</button>',
	runtimeError: 'invalid_snippet',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
