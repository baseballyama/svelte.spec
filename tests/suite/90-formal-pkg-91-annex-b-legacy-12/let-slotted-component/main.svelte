<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	let v = 'parent';
</script>

<Child><Leaf label={v} slot="x" let:v other={v + '!'}>in {v}</Leaf><svelte:component this={Leaf} slot="y" let:o={{ a }} label={a} {...{ other: a }}><i>{a}{v}</i></svelte:component></Child><button onclick={() => { v = 'changed' }}>x</button>
