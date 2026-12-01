import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.component.spread"],
	description: "An attach tag on a dynamic component (a reactive component binding or svelte:component) is applied to the element the instance spreads its props onto, and again to that of each new instance",
	kind: 'runtime',
	html: '<button>swap</button><p></p><p></p>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, [['attach', 'P'], ['svelte:component', 'P']]);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><i></i><i></i>');
		assert.deepEqual(logs.slice(2).sort(), [['attach', 'I'], ['cleanup', 'P'], ['svelte:component', 'I'], ['svelte:component cleanup', 'P']].sort());
	}
});
