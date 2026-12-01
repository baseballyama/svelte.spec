import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.effect-context"],
	description: "An action may create effects with $effect; they re-run independently and are destroyed with the element",
	kind: 'runtime',
	html: '<button>color</button><button>hide</button><p data-color="red">text</p>',
	ssrHtml: '<button>color</button><button>hide</button><p>text</p>',
	test({ target, assert, logs, flushSync }) {
		const [color, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['action', ['effect', 'red']]);
		color.click();
		flushSync();
		assert.equal(target.querySelector('p').getAttribute('data-color'), 'blue');
		hide.click();
		flushSync();
		assert.deepEqual(logs, ['action', ['effect', 'red'], ['teardown', 'red'], ['effect', 'blue'], ['teardown', 'blue']]);
	}
});
