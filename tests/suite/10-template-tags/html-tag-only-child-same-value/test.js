import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.update', 'html-tag.only-child'],
	description: 'When the value of an HTML tag that is the only child of an element is set to an equal string, the DOM is not changed (ported from runtime-legacy/raw-mustaches-preserved)',
	kind: 'runtime',
	html: '<button>same</button><div><p>does not change</p></div>',

	test({ target, assert, flushSync }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>same</button><div><p>does not change</p></div>');
		assert.equal(target.querySelector('p'), p);
	}
});
