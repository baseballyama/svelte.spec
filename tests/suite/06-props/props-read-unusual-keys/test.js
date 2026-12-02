import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.read.value', 'props.decl.rename', 'props.server.fallback'],
	description: 'Props with a numeric key, a key with unusual characters and a non-ASCII key read the values passed by the parent (ported from runtime-runes/props-alias-weird)',
	kind: 'runtime',
	html: '<p>0 1 u</p>'
});
