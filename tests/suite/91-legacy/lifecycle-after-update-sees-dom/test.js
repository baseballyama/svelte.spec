import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.lifecycle.after-update', 'legacy.lifecycle.server'],
	description: 'afterUpdate runs after the DOM has been created and after it has been updated, so it sees the new content (ported from runtime-legacy/after-render-triggers-update); afterUpdate does not run on the server, so the second paragraph stays empty there',
	kind: 'runtime',
	html: '<p>hello!</p><p>hello!</p><button>x</button>',
	ssrHtml: '<p>hello!</p><p></p><button>x</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>goodbye!</p><p>goodbye!</p><button>x</button>');
	}
});
