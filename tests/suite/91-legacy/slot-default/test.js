import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.default', 'legacy.slot.content-scope'],
	description: 'A slot element without a name renders the default slot content passed by the parent, which stays bound to the parent state',
	kind: 'runtime',
	html: '<div class="box"><button>0</button></div>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div class="box"><button>1</button></div>');
	}
});
