import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering does not change HTML already produced when a $state variable, a deeply reactive $state object and the source of a $derived are changed by a later template expression: the earlier expression tags and attribute keep the old values, the later ones show the new values',
	kind: 'ssr',
	html: '<p>0</p> <p>0</p> <p title="0">0 a</p> <p>1</p> <p>1 a,b</p>'
});
