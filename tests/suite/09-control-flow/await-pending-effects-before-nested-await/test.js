import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'attach.call', 'conformance.runtime.client'],
	description:
		'The attachments of a pending fragment that contains another await block run when the outer promise has settled (expected failure: the reference never runs them). Not in server mode: attachments do not run on the server',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	async test({ target, assert, tick, logs }) {
		for (let i = 0; i < 5; i++) await tick();
		assert.htmlEqual(target.innerHTML, '<p id="outer">1</p><i>wait</i>');
		assert.deepEqual([...logs].sort(), ['attach outer', 'bind outer']);
	}
});
