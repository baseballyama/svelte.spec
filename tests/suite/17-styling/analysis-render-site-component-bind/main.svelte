<script>
	import Comp from './Comp.svelte';
	let v = $state(0);
</script>

{#snippet u()}<p class="u">x</p>{/snippet}

<div class="bound"><Comp bind:value={v} /></div>

<style>
	.bound .u { color: red; }
</style>
