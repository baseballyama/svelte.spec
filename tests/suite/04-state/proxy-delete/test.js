import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete"],
	description: "Deleting a property makes it absent and re-runs the reactions that read it",
	kind: 'runtime',
	html: '<button>delete</button><p>x true name,other x</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, ' false other x');
	}
});
