import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.context-parent'],
	description: 'A tree mounted while a component context is current (in an onMount callback) sees the context of that component; a tree mounted from an event handler does not',
	kind: 'runtime',
	html: '<button>go</button><div><p>onMount true main</p></div><div></div>',
	ssrHtml: '<button>go</button><div></div><div></div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>go</button><div><p>onMount true main</p></div><div><p>handler false</p></div>');
	}
});
