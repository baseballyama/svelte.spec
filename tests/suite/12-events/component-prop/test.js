import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.component.prop","event.component.no-listener"],
	description: "on-prefixed attributes of components are props; no listener is added",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>text function</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
	}
});
