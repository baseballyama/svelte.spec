import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.spread', 'component.props.live'],
	description: 'A spread of reactive state is live: added, removed and replaced properties are reflected in the props of the child',
	kind: 'runtime',
	html: '<button>change</button><button>replace</button><p>[a=number:1]</p>',

	test({ target, assert, flushSync }) {
		const [change, replace] = target.querySelectorAll('button');
		change.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>[b=number:2]</p>');
		replace.click();
		flushSync();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>[z=number:26]</p>');
	}
});
