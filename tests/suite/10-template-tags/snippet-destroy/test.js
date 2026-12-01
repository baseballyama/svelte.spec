import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.destroy"],
	description: "When the render tag is removed, the snippet instance is destroyed and the teardowns of its effects run",
	kind: "runtime",
	html: "<button>hide</button><b>x</b><i>logger</i>",

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['mount']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
		assert.deepEqual(logs, ['mount', 'teardown']);
	}
});
