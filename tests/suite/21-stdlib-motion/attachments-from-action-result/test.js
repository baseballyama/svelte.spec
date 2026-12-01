import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.result"],
	description: "An action that returns undefined, null or an object without update and destroy is applied without error",
	html: "<button>count</button><button>hide</button><p></p><p></p><p></p><p></p>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['action 0 0', 'action 1 0', 'action 2 0', 'action 3 0']);
		const [count, hide] = target.querySelectorAll('button');
		count.click();
		flushSync();
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['action 0 0', 'action 1 0', 'action 2 0', 'action 3 0']);
		assert.htmlEqual(target.innerHTML, '<button>count</button><button>hide</button>');
	},
});
