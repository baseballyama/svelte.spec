import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.cycle"],
	description: "A state proxy may contain itself",
	kind: 'runtime',
	html: '<button>hello true</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>bye true</button>');
	}
});
