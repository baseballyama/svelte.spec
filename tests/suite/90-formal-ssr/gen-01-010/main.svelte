<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8, v9 } = $props();
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#if ">Zé"}{#key v0}{v1}"éab{#if v2}{v3}{v4}{:else}{" \"\t"}bxx">'a&amp;{/if}{/key}{#key v5}<i>{false}&lt;&#123;b &lt;&#123;'&amp;</i><i id={"{<x \"a"}>xZ&#123;Z>—"&#125;&lt;&#125;</i>{#if v6}é1——1&lt;b 
Z&amp;<code data-c="Z&#123;>'{" x\t1}"}&amp;—" data-s="1&amp;>b">bé&#123;<mark>{v7}{v8}</mark></code>{:else}{v9}"&amp;1{/if}{/key}{/if}
