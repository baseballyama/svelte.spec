<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0, v1, v2 } = $props();
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{#each v0 as it0}{#key v1}{#key it0}{it0}{"<"}{true}{/key}{/key}{/each}{#each v2 as it0, i0}{it0}{/each}
