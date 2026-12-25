<svelte:options immutable={false} accessors={false} />

<script>
	let o = { n: 1 };
	let p = 1;
	let r = 3;
	export { p as q, r };
</script>

<button onclick={() => (p = 4)}>assign</button>
<button onclick={() => {
	o.n = 2;
	o = o;
}}>same</button>
<p>{o.n}</p>
<p>{p}</p>
<p>{r}</p>
