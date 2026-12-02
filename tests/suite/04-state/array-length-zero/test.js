import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.truncate", "state.array.length"],
	description: "Setting length to 0 empties an each block, and pushing afterwards fills it again",
	kind: 'runtime',
	html: '<button>clear</button><button>push</button><p>a</p><p>b</p><span>2</span>',

	test({ target, assert, flushSync }) {
		const [clear, push] = target.querySelectorAll('button');
		clear.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><button>push</button><span>0</span>');
		push.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button><button>push</button><p>z</p><span>1</span>');
	}
});
