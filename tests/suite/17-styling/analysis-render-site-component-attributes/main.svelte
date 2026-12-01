<script>
	import Comp from './Comp.svelte';
	let n = $state(1);
</script>

{#snippet s()}<p class="inner">x</p>{/snippet}

<div><Comp title="x{n + 1}" /></div>
<section><Comp title={n + 1} /></section>

<style>
	div .inner { color: red; }
	section .inner { color: red; }
</style>
