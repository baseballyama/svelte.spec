<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	let { v0 } = $props();
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

<span data-l="h" onclick={h0}>&amp;>Z&lt;</span>{#each v0 as it0}<div><style>.a{color:red}</style></div>{/each}
