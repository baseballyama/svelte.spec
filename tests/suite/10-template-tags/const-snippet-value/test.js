import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.value', 'const.reactive', 'render.optional'],
	description: 'A const tag whose value switches between undefined and a snippet, passed as a prop, is rendered by an optional render tag of the child (ported from runtime-runes/const-snippet-reactive)',
	kind: 'runtime',
	html: '<button>inc</button><div></div>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><div><p>snip</p></div>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><div></div>');
	}
});
