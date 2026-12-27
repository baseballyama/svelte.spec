<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let a = $state('parent');
	let n = $state(1);
</script>

<Child>{a}{n}<button onclick={() => { n += 1 }}>x</button><svelte:fragment slot="x">{a}{#if n > 1}{n}{/if}</svelte:fragment></Child>
