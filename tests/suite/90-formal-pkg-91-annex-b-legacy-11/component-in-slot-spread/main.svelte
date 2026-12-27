<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	let o = { label: 'o' };
</script>

<Child><Leaf {...o} slot="x" /><Leaf slot="y" {...o} /></Child><button onclick={() => { o = { slot: 'z', label: 'p' } }}>x</button>
