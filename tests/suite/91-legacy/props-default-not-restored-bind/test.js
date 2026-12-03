import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.default-not-restored'],
	description: 'With bind:, the default value is written back to the parent, which counts as a value passed by the parent: when the parent then sets undefined, the prop becomes undefined, not the default',
	kind: 'runtime',
	html: '<p>d</p><output>d</output><button>clear</button>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p></p><output></output><button>clear</button>');
	}
});
