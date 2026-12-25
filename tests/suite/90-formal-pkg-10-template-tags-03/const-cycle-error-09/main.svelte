<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#each [1] as i}{i}{:else}{@const a = b}{@const b = a}{a}{/each}
