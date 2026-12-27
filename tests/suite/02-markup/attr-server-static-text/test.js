import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.server.serialize', 'attr.runtime.static'],
	description: 'Server rendering outputs a static attribute with its text, also when the name is hidden or a boolean attribute name',
	kind: 'runtime',
	html: '<p hidden="x">a</p><button disabled="y">b</button><p hidden="">c</p><p translate="maybe &amp; &quot;more&quot;">d</p>'
});
