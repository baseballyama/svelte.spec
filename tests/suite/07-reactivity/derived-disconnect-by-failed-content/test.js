import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'reactivity.get.tracks', 'if.update.switch'],
	description:
		'A derived that an {#if} block has read stays connected when content that the block creates in the same run reads it too and is destroyed by an error boundary, so a later change removes the content (expected failure: the reference disconnects the derived and loses the update). Not in server mode: the exception leaves the server renderer',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	html: '<button>v</button><b>failed</b>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>v</button>');
	}
});
