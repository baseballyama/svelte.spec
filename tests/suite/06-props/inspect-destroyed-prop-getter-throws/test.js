import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.destroy', 'inspect.exception'],
	description: 'When the component is destroyed because the state its inspected prop is computed from goes away, the callback is not called again and no error is reported (ported from runtime-runes/inspect-derived-if-destroy; no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	html: '<ul><li>1</li><li>2</li></ul><button>clear</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button>');
		assert.deepEqual(logs, [['init', 2]]);
	}
});
