<script>
	let obj = { a: { b: 1 } };
	let other = obj.a;
</script>

<button on:click={() => (obj.a.b += 1)}>inc</button>
<p>{obj.a.b}</p>
<p>{JSON.stringify(obj)}</p>
