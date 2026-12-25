import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.update'],
	description: "A dynamic attribute applied as a property is not written again when only another attribute of the element changes, so a details element that the user opened stays open (client and hydrate only: about an update)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, flushSync, assert }) {
		const [details] = target.querySelectorAll('details');
		const [other, close] = target.querySelectorAll('button');
		details.open = true;
		other.click();
		flushSync();
		assert.equal(details.title, '1');
		assert.equal(details.open, true);
		close.click();
		flushSync();
		assert.equal(details.open, true);
	}
});
