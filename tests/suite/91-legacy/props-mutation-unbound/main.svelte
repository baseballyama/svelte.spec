<script>
	import Child from './Child.svelte';
	let o = { a: { n: 0 } };
</script>

<Child obj={o} />
<p>{o.a.n}</p>
<button class="replace" on:click={() => (o = { a: { n: 10 } })}>replace</button>
