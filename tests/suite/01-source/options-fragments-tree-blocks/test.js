import { defineTest } from '#harness';

export default defineTest({
spec: ['options.fragments'],
	description: 'fragments: "tree" produces the same DOM for blocks, also after updates, removal and re-insertion',
	kind: 'runtime',
	compileOptions: { fragments: 'tree' },
	html: '<button>x</button><p>shown</p><ul><li>a</li></ul>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>x</button><span>hidden</span><ul><li>a</li><li>b</li></ul>');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>x</button><p>shown</p><ul><li>a</li><li>b</li><li>b</li></ul>');
	}
});
