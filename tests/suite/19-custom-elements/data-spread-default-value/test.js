import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.spread'],
	description: "Spread properties named defaultValue and defaultChecked are assigned as properties of a custom element that has no setter of these names, also when their value becomes null or they disappear (client only: the server serializes attributes)",
	kind: 'runtime',
	modes: ['client'],

	async test({ target, assert, flushSync, logs }) {
		const elements = [...target.children].slice(0, 2);
		for (const el of elements) {
			assert.equal(el.defaultValue, 'a');
			assert.equal(el.defaultChecked, 'b');
			assert.deepEqual(el.getAttributeNames(), ['other']);
		}
		target.querySelector('button').click();
		flushSync();
		for (const el of elements) {
			assert.equal(el.defaultValue, null);
			assert.equal(el.defaultChecked, null);
			assert.deepEqual(el.getAttributeNames(), []);
		}
	}
});
