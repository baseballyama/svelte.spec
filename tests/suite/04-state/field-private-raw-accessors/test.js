import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.reactive"],
	description: "A private $state.raw field written through a user-defined setter is reactive (port of runtime-runes/class-private-raw-state)",
	kind: 'runtime',
	html: '<button>0</button>',

	test({ target, assert, flushSync }) {
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
	}
});
