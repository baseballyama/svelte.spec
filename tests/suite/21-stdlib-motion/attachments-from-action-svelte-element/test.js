import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.call","lib.attachments.from-action.destroy"],
	description: "fromAction on svelte:element: when the tag changes, the action of the old element is destroyed and the action is called for the new element",
	html: "<button>change</button><div></div>",
	kind: "runtime",
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['create DIV']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['create DIV', 'destroy DIV', 'create SECTION']);
		assert.htmlEqual(target.innerHTML, '<button>change</button><section></section>');
	},
});
