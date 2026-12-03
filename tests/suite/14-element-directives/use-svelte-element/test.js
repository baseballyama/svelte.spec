import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.svelte-element"],
	description: "use: on svelte:element applies to the rendered element and is re-applied to the new element when the tag changes",
	kind: 'runtime',
	html: '<button>change</button><em>x</em>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>change</button><strong>x</strong>');
		assert.deepEqual(logs[0], ['apply', 'EM']);
		// the order of the teardown on the old element and the setup on the new element is not specified
		assert.deepEqual(logs.slice(1).map(String).sort(), ['apply,STRONG', 'destroy,EM']);
	}
});
