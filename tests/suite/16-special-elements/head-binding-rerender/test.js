import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.server', 'ssr.bind.rerender'],
	description: 'When a child assigns a binding during server rendering and the parent renders again, the head content of the parent and of every child appears once, with the values of the last rendering (ported from server-side-rendering/head-no-duplicates-with-binding and head-with-multiple-binding-components)',
	kind: 'ssr',
	html: '<span>set</span><span>set</span><span>set</span>',
	head: '<link rel="canonical" href="/test"><meta name="spec-parent" content="set"><meta name="spec-child" content="set"><meta name="spec-child" content="set"><meta name="spec-child" content="set">'
});
