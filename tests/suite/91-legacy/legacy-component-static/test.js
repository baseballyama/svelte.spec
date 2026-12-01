import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.svelte-component.static-elements'],
	description: 'In legacy mode a component element whose name is a reassigned variable is not re-created when the variable changes',
	kind: 'runtime',
	html: '<p>A</p><button>swap</button><p>false</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>A</p><button>swap</button><p>true</p>');
	}
});
