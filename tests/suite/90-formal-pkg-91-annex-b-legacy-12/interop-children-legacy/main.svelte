<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	let a = 'a';
	let n = 1;
</script>

<Child>{a}<b>{n}<button onclick={() => { n += 1 }}>x</button></b><Leaf>{a}</Leaf><u slot="x">x</u></Child><Leaf /><Leaf> <u slot="x">x</u></Leaf><button onclick={() => { a = 'A' }}>x</button>
