<script>
	const a = Promise.resolve('a');
	const b = Promise.resolve('b');
	const c = Promise.reject('c');
	c.catch(() => {});
	const d = new Promise(() => {});
	let promise = $state(a);
</script>

<button onclick={() => (promise = b)}>b</button>
<button onclick={() => (promise = c)}>c</button>
<button onclick={() => (promise = d)}>d</button>
<button onclick={() => (promise = a)}>a</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{:catch e}<s>{e}</s>{/await}</output>
