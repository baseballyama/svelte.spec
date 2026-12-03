import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.only-child', 'html-tag.siblings', 'html-tag.update'],
	description: 'An HTML tag with a sibling inside tbody inserts table rows parsed outside any table context, next to the existing row (ported from runtime-legacy/raw-mustaches-td-tr)',
	kind: 'runtime',
	html: '<button>change</button><table><tbody><tr><td>5</td><td>7</td></tr><tr><td>1</td><td>2</td></tr></tbody></table>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>change</button><table><tbody><tr><td>5</td><td>7</td></tr><tr><td>3</td></tr><tr><td>4</td></tr></tbody></table>'
		);
	}
});
