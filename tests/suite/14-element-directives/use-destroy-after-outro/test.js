import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.destroy"],
	description: "With an outro transition, destroy is called after the transition has finished and the element has been removed",
	kind: 'runtime',
	html: '<button>hide</button><div></div>',
	test({ target, assert, logs, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		raf.tick(50);
		assert.deepEqual(logs, []);
		assert.ok(target.querySelector('div'));
		raf.tick(150);
		assert.deepEqual(logs, [['destroy', false]]);
		assert.equal(target.querySelector('div'), null);
	}
});
