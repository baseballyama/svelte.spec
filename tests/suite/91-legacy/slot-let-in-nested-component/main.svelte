<script>
	import Outer from './Outer.svelte';
	import Inner from './Inner.svelte';
	let prop = 'a';
</script>

<Outer {prop} let:value>
	<Inner><b>{value}</b></Inner>
</Outer>
<button on:click={() => (prop = 'b')}>x</button>
