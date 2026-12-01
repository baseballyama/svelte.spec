import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.destroy"],
	description: "destroy is called once, as a method of the returned object, after the element has been removed from the document",
	kind: 'runtime',
	html: '<button>inc</button><button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.deepEqual(logs, []);
		hide.click();
		flushSync();
		assert.deepEqual(logs, [['destroy', true, 0, false]]);
	}
});
