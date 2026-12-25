import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.proxy.delete-inherited-key'],
	description: 'Deleting an inherited property of a state proxy hides it, unlike on an ordinary object, until it is assigned; the prototype is unchanged; deleting an own property that shadows an inherited one does not make the inherited one visible (client only: the server does not create state proxies)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, logs }) {
		const [show, remove, assign] = target.querySelectorAll('button');
		show.click();
		remove.click();
		show.click();
		assert.equal(typeof {}.toString, 'function');
		assert.equal(typeof [].at, 'function');
		assign.click();
		show.click();
		assert.deepEqual(logs, [
			['function', true, 'function', 'object'],
			[true, true, true],
			['undefined', false, 'undefined', 'undefined'],
			['function', true, 'undefined', 'undefined']
		]);
	}
});
