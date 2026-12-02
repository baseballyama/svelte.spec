import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.passing.proxy", "state.array.methods"],
	description: "A child that receives an array state proxy as a prop observes elements pushed by the parent (port of runtime-runes/readonly-state-push)",
	kind: 'runtime',
	html: '<button>add</button><p>1</p><p>2</p><p>3</p><p>4</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>add</button><p>1</p><p>2</p><p>3</p><p>4</p><p>0</p>');
	}
});
