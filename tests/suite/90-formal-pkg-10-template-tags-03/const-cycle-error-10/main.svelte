<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#await o then v}{@const a = b}{@const b = a}{a}{:catch e}{e}{/await}
