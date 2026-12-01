import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.mount', 'legacy.api.v4.mount-on'],
	description: 'With compatibility.componentApi 4, the object returned by mount also has $set and $on',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { compatibility: { componentApi: 4 } },
	html: '<button>1</button>',
	test({ assert, instance, target, logs, flushSync }) {
		instance.$on('ping', (e) => console.log('ping', e.detail));
		instance.$set({ value: 2 });
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
		target.querySelector('button').click();
		assert.deepEqual(logs, [['ping', 2]]);
	}
});
