import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.server'],
	description: 'Server rendering renders slot content and fallbacks as the client does',
	kind: 'ssr',
	html: '<section><i slot="a">1</i>|fd</section>'
});
