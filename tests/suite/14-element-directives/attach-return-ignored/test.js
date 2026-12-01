import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.return.ignored"],
	description: "A return value of an attachment that is not callable is ignored",
	kind: 'runtime',
	html: '<button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, []);
		assert.htmlEqual(target.innerHTML, '<button>hide</button>');
	}
});
