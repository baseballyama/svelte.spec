import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.immutable.equality', 'legacy.props.mutation', 'legacy.props.bind-runes-child-mutation'],
	description: "A mutation by a child of an object that an immutable parent bound does not invalidate the binding of the parent (client and hydrate: the updates are made by the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, logs }) {
		const [legacy, runes, assign] = target.querySelectorAll('button');
		logs.length = 0;
		legacy.click();
		flushSync();
		runes.click();
		flushSync();
		assert.deepEqual(logs, []);
		assign.click();
		flushSync();
		assert.deepEqual(logs, ['x 7', 'y 7']);
	}
});
