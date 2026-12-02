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

{#if 137}&#123;&amp; &lt;&lt;{"{"}'
'"&lt;<span data-l="h" onclick={h0}>{"—bé"}b1"</span>{/if}{v0}{v1}<img alt={v2} />
