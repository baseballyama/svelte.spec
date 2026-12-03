import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.props'],
	description: 'When the props given to mount are a state proxy, properties added to it later and removed from it again are reflected in the instance (adapted from runtime-runes/mount-props-updates)',
	kind: 'runtime',
	html: '<button>add</button><button>remove</button><div><p>foo default</p></div>',
	ssrHtml: '<button>add</button><button>remove</button><div></div>',

	test({ target, assert, flushSync }) {
		const [add, remove] = target.querySelectorAll('button');
		add.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<p>FOO bar</p>');
		remove.click();
		flushSync();
		assert.htmlEqual(target.querySelector('div').innerHTML, '<p>FOO default</p>');
	}
});
