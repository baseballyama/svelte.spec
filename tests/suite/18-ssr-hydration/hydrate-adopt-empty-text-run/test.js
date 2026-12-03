import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.adopt', 'hydrate.text.repair'],
	description:
		'A text run of several expression tags that is empty on the server (so the server output has no text node for it) is hydrated without a hydration mismatch, and is updated afterwards',
	kind: 'runtime',
	html: '<div><code></code></div><button>go</button>',
	test({ target, assert, flushSync }) {
		const code = target.querySelector('code');
		target.querySelector('button')?.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>AB<code>C</code></div><button>go</button>');
		assert.equal(target.querySelector('code'), code);
	}
});
