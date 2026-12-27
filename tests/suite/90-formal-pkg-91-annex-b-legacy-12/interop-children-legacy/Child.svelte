<svelte:options runes={true} />

<script>
	import Leaf from './Leaf.svelte';
	let { children } = $props();
	let a = $state('child');
	let on = $state(true);
</script>

<p>{@render children()}</p>{#if on}<Leaf {children} />{/if}<button onclick={() => { on = !on }}>x</button>
