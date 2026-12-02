import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.import-mutation', 'legacy.state.const-mutation', 'legacy.reactive.dependencies'],
	description: 'Mutating an import or a const binding invalidates it, so reactive statements and template expressions that read it run again (ported from runtime-legacy/reactive-import-statement)',
	kind: 'runtime',
	html: '<p>1+2=3</p><p>1+2=3</p><button>add</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1+2+3=6</p><p>1+2+3=6</p><button>add</button>');
	}
});
