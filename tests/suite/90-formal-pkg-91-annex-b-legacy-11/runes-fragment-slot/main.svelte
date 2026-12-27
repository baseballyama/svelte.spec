<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Counter from './Counter.svelte';
	let a = $state('a');
</script>

<Child><svelte:fragment slot="x" title="ignored">t{a}<b>b</b>{#if a}<i>{a}</i>{/if}<Counter label="c" /></svelte:fragment>rest</Child><button onclick={() => { a = 'b' }}>x</button>
