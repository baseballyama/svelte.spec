<script>
	import Leaf from './Leaf.svelte';
	let a = 'mid';
</script>

<Leaf><p><slot>none {a}</slot></p>{#if a}<slot name="x"><i>fx {a}</i></slot>{/if}<Leaf><slot name="x" /></Leaf><slot slot="z" /></Leaf><button onclick={() => { a = 'Mid' }}>x</button>
