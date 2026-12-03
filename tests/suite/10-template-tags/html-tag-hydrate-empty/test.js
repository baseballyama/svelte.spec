import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.hydrate.adopt', 'html-tag.hydrate.warning', 'html-tag.update'],
	description: 'Hydrating HTML tags whose value is the empty string on both sides emits no warning, and a later value is inserted at the position of the tag (ported from hydration/raw-empty)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	html: '<button>fill</button><div></div><p>az</p>',
	runtimeWarnings: [],

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>fill</button><div><b>x</b></div><p>a<b>x</b>z</p>');
	}
});
