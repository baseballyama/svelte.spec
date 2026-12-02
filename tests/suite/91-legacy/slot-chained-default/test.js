import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.default', 'legacy.slot.content-scope'],
	description: 'A slot element used as default slot content of another component passes the content through, and it stays bound to the state of the outermost parent (ported from runtime-legacy/component-slot-chained)',
	kind: 'runtime',
	html: '<section>one</section><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<section>two</section><button>x</button>');
	}
});
