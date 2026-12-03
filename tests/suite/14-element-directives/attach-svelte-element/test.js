import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.svelte-element"],
	description: "An attach tag on svelte:element applies to the rendered element and is re-applied to the new element when the tag changes",
	kind: 'runtime',
	html: '<button>change</button><em>x</em>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs[0], ['attach', 'EM']);
		// the order of the teardown on the old element and the setup on the new element is not specified
		assert.deepEqual(logs.slice(1).map(String).sort(), ['attach,STRONG', 'cleanup,EM']);
	}
});
