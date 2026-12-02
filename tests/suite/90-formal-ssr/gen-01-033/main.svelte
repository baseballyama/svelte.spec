<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2, v3, v4, v5, v6, v7, v8 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{v0}{#key v1}{#if v2}{#key v3}>&lt;&#123;xxx<input type="text" required={v4} />{/key}{#each v5 as it0, i0}&#125;&amp;é&amp;&amp;{:else}{v6}{v7}"x&lt;x{/each}{/if}{/key}{#each v8 as it0}<em data-s="&amp;—a&lt;">{null}{it0}>" 1><span data-l="h" onclick={h0}>{it0}1&lt;Z
a1</span></em>{/each}
