import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.elements-proxied"],
	description: "Objects pushed into an array state proxy are deeply reactive",
	kind: 'runtime',
	html: '<button>add</button><button>finish</button>',

	test({ target, assert, flushSync }) {
		const [add, finish] = target.querySelectorAll('button');
		add.click();
		flushSync();
		finish.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>finish</button><p>true</p>');
	}
});
