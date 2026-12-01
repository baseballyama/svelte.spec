import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.get-missing"],
	description: "Reading a missing property returns undefined and re-runs the reaction when the property is added",
	kind: 'runtime',
	html: '<button>add</button><p>missing</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><p>added</p>');
	}
});
