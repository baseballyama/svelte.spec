import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.insert', 'html-tag.update', 'html-tag.server'],
	description: 'In legacy mode an HTML tag inserts its markup as parsed (misnested and unclosed tags are repaired by the HTML parser), an empty string inserts nothing, and updates replace the nodes; the server outputs the misnested markup verbatim, checked on the raw server string because the HTML comparison would repair it (ported from runtime-legacy/raw-mustaches and server-side-rendering/raw-mustaches)',
	kind: 'runtime',
	html: '<button>next</button><p>before<span><em>raw html!!!\\o/</em></span>after</p>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>beforeafter</p>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>beforehow about <strong>unclosed elements?</strong>after</p>');
	},

	testServer({ html, assert }) {
		// comments (hydration markers) are not part of the checked text
		assert.ok(html.replace(/<!--.*?-->/g, '').includes('<span><em>raw html!!!\\o/</span></em>'), html);
	}
});
