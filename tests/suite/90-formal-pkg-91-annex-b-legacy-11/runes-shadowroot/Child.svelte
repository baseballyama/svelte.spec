<svelte:options runes={true} />

<script>
	import Leaf from './Leaf.svelte';
	let n = $state('n');
</script>

<div shadowrootmode="open"><slot name="x">own {n}</slot><p><slot></slot>{#if n}<slot name={n}></slot>{/if}<Leaf><slot name="x"></slot></Leaf></p></div><slot name="x" /><slot />
