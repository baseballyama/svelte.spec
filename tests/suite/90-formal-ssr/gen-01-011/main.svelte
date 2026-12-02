<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16 } = $props();
	const h0 = () => console.log('h0');
	const h1 = () => console.log('h1');
	const h2 = () => console.log('h2');
	const h3 = () => console.log('h3');
	const h4 = () => console.log('h4');
	const h5 = () => console.log('h5');
	const h6 = () => console.log('h6');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if true}{#if v0}{#if ""}{v1}{v2}<strong data-s="1&quot;" title={"1 x"}>x&lt;'&lt;&#125;<label lang="en">&#125;x""&#125;{false}<span data-l="h" onclick={h0}>{""}—Zx	"b</span></label></strong>{:else}é>&lt;Zx{v3}<span data-l="h" onclick={h1}>Z"{"\n\t—\""}>"</span>{/if}{"b} {\""}{/if}{#each v4 as it0}<span data-l="h" onclick={h2}>&lt;
b'xZ&lt;a</span>{#key it0}—	b'>b—1x<span data-l="h" onclick={h3}>>—é1{it0}ZZ></span>{/key}{/each}{:else}<mark aria-label={v5}>{#key "Z—{'—"}11&lt;ax&amp;&amp;éa<div lang="en" data-c="&lt;>{v6}axé">{v7}>a&#125;Z&lt;x"</div>{/key}<span data-l="h" onclick={h4}>—a</span></mark>{#each v8 as it0}{#if false}—Zxb1<span data-l="h" onclick={h5}>&lt;&amp;é{45}</span>{:else}bx&#125;é{/if}{:else}{#each v9 as it0}—&#123;&amp;{:else}1&#125;{/each}{#if "{{a"}{v10}{v11}1	"
&#123;—{:else}{v12}<article data-s=">1—&quot;">&amp;1<span id={v13}>'&lt;&#125;{v14}{v15}<label id={v16}>xZ&#125;"""1a&#123;Z&#123;"<div><style>.a{color:red}</style></div></label></span></article>{/if}{/each}{/if}<span data-l="h" onclick={h6}>'Z&lt;</span>
