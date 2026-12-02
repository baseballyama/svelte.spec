import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.reactive", "state.field.private-receiver"],
	description: "A public state field coexists with user private fields named #count and #_count; the generated members do not collide with them (port of runtime-runes/class-state-init-conflict)",
	kind: 'runtime',
	html: '<button>0 200</button>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1 200</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2 200</button>');
	}
});
