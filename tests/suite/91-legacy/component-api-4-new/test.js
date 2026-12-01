import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.new', 'legacy.api.v4.set', 'legacy.api.v4.on', 'legacy.api.v4.destroy', 'legacy.api.v4.accessors'],
	description: 'With compatibility.componentApi 4, a component can be instantiated with new; the instance has $set, $on, $destroy and prop accessors, whose $set is applied at the next flush and whose accessors update synchronously',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { compatibility: { componentApi: 4 } },
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			'<button>a</button>',
			['hello', 'a'],
			['<button>a</button>', 'b'],
			['<button>b</button>', 'b'],
			'<button>c</button>',
			'""'
		]);
	}
});
