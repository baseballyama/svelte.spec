import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.per-instance", "state.field.reactive"],
	description: "Each instance has its own state; private state fields are reactive",
	kind: 'runtime',
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync }) {
		const [first] = target.querySelectorAll('button');
		first.click();
		first.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button><button>0</button>');
	}
});
