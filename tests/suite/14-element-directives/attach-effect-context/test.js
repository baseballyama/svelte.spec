import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.effect-context"],
	description: "An attachment may create effects with $effect; they re-run without re-running the attachment and are destroyed with it",
	kind: 'runtime',
	html: '<button>color</button><button>hide</button><canvas title="red"></canvas>',
	ssrHtml: '<button>color</button><button>hide</button><canvas></canvas>',
	test({ target, assert, logs, flushSync }) {
		const [color, hide] = target.querySelectorAll('button');
		color.click();
		flushSync();
		assert.deepEqual(logs, ['setup', ['paint', 'red'], ['unpaint', 'red'], ['paint', 'blue']]);
		hide.click();
		flushSync();
		assert.deepEqual(logs.slice(4), [['unpaint', 'blue'], 'cleanup']);
	}
});
