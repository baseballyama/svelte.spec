import { defineTest } from '#harness';

export default defineTest({
spec: ['source.module-script.scope', 'mode.rune-reference'],
	description: 'Runes used in a function of the module script select runes mode and work in instances that call it',
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
