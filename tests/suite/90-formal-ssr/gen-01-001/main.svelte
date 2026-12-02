<script>
	import { hydrate, mount, unmount, flushSync } from 'svelte';
	import Self from './main.svelte';
	const h0 = () => console.log('h0');
	// the test creates more instances of this component, with reactive props
	function reactive(object) {
		const state = $state(object);
		return state;
	}
	export const api = { hydrate, mount, unmount, flushSync, Self, reactive };
</script>

{"{> \""}b1x&lt;<span data-l="h" onclick={h0}>x&amp;{"—"}{"\"} 1}"}</span>
