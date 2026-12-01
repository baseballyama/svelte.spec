import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.mount', 'legacy.api.v4.mount-on'],
	description: 'With compatibility.componentApi 4, $set of the object returned by mount sets every given key that is in the object (including exports), and $on adds a component event listener',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { compatibility: { componentApi: 4 } },
	html: '<p>1</p>',
	test({ assert, instance, target, logs, flushSync }) {
		instance.$on('ping', (e) => console.log('ping', e.detail));
		instance.fire();
		assert.deepEqual(logs, [['ping', 1]]);
		instance.$set({ value: 2, missing: 3 });
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>2</p>');
		assert.equal('missing' in instance, false);
		instance.$set({ fire: 5 });
		assert.equal(instance.fire, 5);
	}
});
