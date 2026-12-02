<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if v0}<strong data-s="&lt;&lt;		&#123;&quot;">{#if v1}{v2}<section lang="en">&#123;ax&#123;a—1—'<code lang="en">{"x'"}</code></section>{:else}é'{v3}<span lang="en">&#123;>"	x></span>{/if}</strong>{:else}{#key v4}{#each v5 as it0, i0}&#123;&#125; a&#123;'&lt;"{it0.n}<article data-c="—&amp;&#125;é{i0}>&amp;">a1&amp;b&lt;"</article>{:else}aé&#123;&#123;<div>&#125;b&lt;{v6}{v7}</div>{/each}{null}—&lt; &amp;Z<div><style>b{margin:0}</style></div>{/key}{#key true}{#key v8}xx&lt;xbb&#123;é<div lang="en" data-c="—'{"1"}&#125;&#123;—&lt;">&#123; aZ&amp;&#123;<article>""&lt;"<label data-s="&amp;b">&lt;Z</label></article></div>{/key}{#if false}{v9}<span data-l="h" onclick={h0}>b	
éé"1a&#125;&lt;	x'</span>{:else}x	—&#125;xa
é&lt;x{v10}{/if}aéé'"{127}{/key}{/if}
