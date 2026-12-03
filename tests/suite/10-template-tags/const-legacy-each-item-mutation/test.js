import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.reactive'],
	description: 'In legacy mode a const tag that aliases the each item follows a mutation of the item and a replacement of an item of an array-like collection (ported from runtime-legacy/const-tag-each-update)',
	kind: 'runtime',
	html: '<button>Show</button><p>0</p><p>1</p><p>2</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Show</button><p>0<b>v</b><i>i</i></p><p>1</p><p>2<b>v</b><i>i</i></p>');
	}
});
