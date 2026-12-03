import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'api.hydrate.interactive'],
	description: 'A dynamic checked attribute whose client value equals the server value (true, and false) leaves the checked property of the hydrated input as in a mount, and later changes set the property (port of runtime-browser/fine-grained-hydration-clean-attr; whether the checked content attribute remains after hydration is not asserted, see the cross-chapter note in FACETS.md)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const [keep, other] = target.querySelectorAll('input');
		assert.equal(keep.checked, true);
		assert.equal(other.checked, false);
		target.querySelector('button').click();
		flushSync();
		assert.equal(keep.checked, false);
		assert.equal(other.checked, true);
	}
});
