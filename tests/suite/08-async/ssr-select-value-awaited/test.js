import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.ssr.await-render', 'async.ssr.order'],
	description: 'When the value of a select and the content or value of its options are awaited, the server marks the matching option as selected',
	kind: 'ssr',
	compileOptions: { experimental: { async: true } },
	html: '<select><option>none</option><option selected>dog</option><option>cat</option></select><select><option value="">none</option><option value="dog" selected>Dog</option><option value="cat">Cat</option></select><select><option selected>42</option></select>',
});
