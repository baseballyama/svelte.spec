import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern.default-once'],
	description: 'A default value of the context pattern that reads state is evaluated again, once, when that state changes, and not when other state changes (client and hydrate: there are no updates on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		const [n, other] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		assert.equal(p.textContent, '110');
		assert.deepEqual(logs.splice(0), ['default 1']);

		other.click();
		flushSync();
		assert.equal(p.textContent, '111');
		assert.deepEqual(logs.splice(0), []);

		n.click();
		flushSync();
		assert.equal(p.textContent, '221');
		assert.deepEqual(logs, ['default 2']);
	}
});
