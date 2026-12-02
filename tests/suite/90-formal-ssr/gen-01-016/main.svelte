<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23 } = $props();
	const h0 = () => console.log('h0');
	const h1 = () => console.log('h1');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if v0}{#key v1}x&amp;—	a'ééZ{/key}<span data-l="h" onclick={h0}>{v2}xZé'a{v3}</span>{/if}{#if v4}{#if v5}<strong data-s="&lt;&quot;">{"<Z"}{"  —"}{v6}</strong>{v7}{v8}{:else}{#each v9 as it0, i0}ébx<br />{/each}{#each v10 as it0, i0}&#123;&#125;&lt;{it0}Z	&amp;—1{/each}{/if}{#each v11 as it0}{#key " &"}Z&lt;&amp;&lt;&#123;éx<section title={it0} data-c="é1>{it0.n}a&quot;	&amp;&amp;&lt;">{it0}{"1—\n} "}<br /></section>{/key}{#key it0}éé<em>Z
'&lt;{v12}{it0.n}<br /></em>{/key}{:else}<div aria-label={"\nZ}\t<"}>é&#123;'</div>&amp;
xé'éé1é{v14}{#each v15 as it0, i0}{it0}{i0}—
'&#125;{:else}x&lt; &lt;ébxx<small id={v16} lang="en">{v17}{v18}a>'</small>{/each}{/each}{#each v19 as it0}{#if it0}>
éa>&lt;{:else}{"{<'\"\té"}<strong data-s="&quot;a	&lt;Z">{false}x'</strong>{/if}{#each v20 as it1}&#123;éx'&#125;Zé{:else}">{v21}{true}{/each}<span data-l="h" onclick={h1}>{it0}{96}</span>{/each}{/if}{#each v22 as it0}{#key "a1>}Za"}Z a'{""}Z&lt;&amp;b{/key}<i title={v23} id={it0}>{it0}</i>{#if 64}<small aria-label={it0}>&#123;b
'&amp;</small>{/if}{/each}
