import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.undefined-primitive"],
	description: "On a custom element that is not defined, a primitive value is set as a String attribute (true becomes \"true\", also for a valueless attribute) and undefined or null removes it (client only: the server renders a valueless attribute as empty)",
	kind: 'runtime',
	modes: ['client'],
	html: '<ce-t-data-undefined-primitive n="1" flag="true" t="true" s="text"></ce-t-data-undefined-primitive><button>clear</button>',

	async test({ assert, flushSync, logs, target, mode }) {
		const el = target.querySelector('ce-t-data-undefined-primitive');
		assert.equal(Object.hasOwn(el, 'n'), false);
		target.querySelector('button').click();
		flushSync();
		assert.equal(el.hasAttribute('n'), false);
	}
});
