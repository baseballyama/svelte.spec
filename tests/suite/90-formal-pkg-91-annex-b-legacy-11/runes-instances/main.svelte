<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Counter from './Counter.svelte';
	let a = $state('a');
</script>

<Child><Counter label={a} /></Child><button onclick={() => { a = 'b' }}>a</button>
