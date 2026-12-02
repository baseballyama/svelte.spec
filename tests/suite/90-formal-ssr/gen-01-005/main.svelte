<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{null}{v0}<label>{#if v1}<b>{v2}x1a"&amp;&#125;{v3}</b>{#if 66}{null}{"\t"}{:else}{v4}{v5}<span data-l="h" onclick={h0}>{v6}{v7}</span>{/if}{/if}</label>
