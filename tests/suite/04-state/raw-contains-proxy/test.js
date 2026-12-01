import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.raw.contains-proxy"],
	description: "A raw array can hold state proxies whose properties stay reactive",
	kind: 'runtime',
	html: '<button>false</button>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true</button>');
	}
});
