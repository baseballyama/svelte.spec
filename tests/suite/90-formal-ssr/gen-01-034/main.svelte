<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<label lang="en">{v0}{#if v1}{#each v2 as it0, i0}{it0.n}'"éx—b<span data-l="h" onclick={h0}>é
	—&lt;a—&#123;</span>{:else}11{/each}{/if}{#key v3}&#123;é'éa&#125;x11<br />{/key}</label>
