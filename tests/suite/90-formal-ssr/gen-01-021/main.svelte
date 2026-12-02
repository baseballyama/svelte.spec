<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#each v0 as it0}a1—&#125; ' b>é&#125;>{:else}<span data-l="h" onclick={h0}>{v1}</span>{#each v2 as it0, i0}{" }—bbZ"}"'&amp;Z&lt;{/each}{/each}
