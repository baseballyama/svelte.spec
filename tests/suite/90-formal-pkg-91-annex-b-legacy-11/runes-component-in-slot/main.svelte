<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	let a = $state('a');
</script>

<Child><Leaf slot="x" label={a} /><Leaf slot="y" let:v label={v}>in {v}</Leaf></Child><button onclick={() => { a = 'b' }}>x</button>
