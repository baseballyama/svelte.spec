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

<section data-s="x	 &lt;b" lang="en">{v0}{#key v1}{#if v2}{v3}<i>{true}<strong>&amp;&#123;	x1Z —1&lt;b</strong></i>{:else}{v4}<strong id={v5} aria-label={v6}>'&amp;1{v7}{"\"Zx"}<span>>bZ{v8}xZ1&#123;</span></strong>{/if}{#each v9 as it0, i0}é1&amp;xxbZ>{:else}&#125;&#125;x><span data-l="h" onclick={h0}>1é</span>{/each}{/key}</section><img alt={v10} />
