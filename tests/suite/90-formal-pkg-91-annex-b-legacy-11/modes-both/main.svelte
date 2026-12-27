<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Counter from './Counter.svelte';
	let a = $state('a');
</script>

<Child let:v>{a}{v}<b slot="x">{a}</b><svelte:fragment slot="y" let:w>{w}<Counter label={w} /></svelte:fragment></Child><Child /><button onclick={() => { a = 'b' }}>x</button>
