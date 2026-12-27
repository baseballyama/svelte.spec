<script>
	import Leaf from './Leaf.svelte';
	let a = 'mid';
</script>

<Leaf><slot name="x" slot="y">fallback {a}</slot><slot slot="z">z {a}</slot></Leaf><button onclick={() => { a = 'Mid' }}>x</button>
