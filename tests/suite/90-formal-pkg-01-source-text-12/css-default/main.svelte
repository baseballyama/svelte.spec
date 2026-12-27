<svelte:options css="injected" />
<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
</script>
<C1 /><C2 /><C1 /><C2 />
<p>1</p>
<style>p { order: 1 }</style>
