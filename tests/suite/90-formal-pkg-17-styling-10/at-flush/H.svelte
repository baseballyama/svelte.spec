<svelte:options css="injected" />

<script>
	import A from './A.svelte';
	import E from './E.svelte';
</script>

<A><p>h</p></A><E><p>h</p></E>

<style>
	@keyframes k { from { opacity: 0; } }
	p { order: 1; animation-name: k; }
	div p { z-index: 1; }
</style>
