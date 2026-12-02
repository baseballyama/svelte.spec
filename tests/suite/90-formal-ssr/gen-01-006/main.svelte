<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26 } = $props();
	const h0 = () => console.log('h0');
	const h1 = () => console.log('h1');
	const h2 = () => console.log('h2');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if v0}{#key v1}{#if v2}aZ'a{v3}<img alt={v4} />{:else}{v5}{/if}<strong aria-label={v6}>{v7}{null}<b>1
>&#125;"a">&amp;—é</b></strong>{/key}{#each v8 as it0, i0}{#key i0}''&amp;{/key}{#if true}>b{:else}{it0.n}{/if}{#if v9}{i0}Z
&lt;&#125;&#123;{/if}{/each}{/if}<section id={v10} title={v11}>{#if null}{#if ""}{" \n"}<img alt={"<xb"} />{:else}&#125;a&lt;1"{/if}{#key "'1\tbb"}{"\"<"}{v12}{/key}{#if v13}{v14}&#125;&lt;""{:else}Zbx1'{v15}{/if}{/if}xééb'&lt;'&#123;&#125;{false}</section><label data-c="—	b
&quot;&amp;{v16}Z 'a"><div id={v17} aria-label={v18}><section data-s=">Z&amp;" title={v19}>&lt;' &lt;&lt;><span data-l="h" onclick={h0}>{v20}>x</span></section>aab
Zb{v21}{#if v22}'Z{/if}</div><span data-l="h" onclick={h1}>{v23}{v24}&amp;'> b&amp;</span>{#each v25 as it0}{#key it0.n}{it0}<span data-l="h" onclick={h2}>{93}{it0.n}</span>{/key}{:else}é&#123; 11é&lt; &#123;a{true}<strong data-s="é'" title={v26}>'x{true}</strong>{/each}</label>
