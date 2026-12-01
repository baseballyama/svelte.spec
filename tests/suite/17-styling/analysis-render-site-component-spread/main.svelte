<script>
	import Comp from './Comp.svelte';
	let o = $state({});
</script>

{#snippet u()}<p class="u">x</p>{/snippet}

<div class="spread"><Comp {...o} /></div>

<style>
	.spread .u { color: red; }
</style>
