<script>
	let resolve, reject;
	let promise = new Promise((r) => (resolve = r));
	let value = 1;
</script>

<button on:click={() => resolve('done')}>resolve</button>
<button on:click={() => (promise = new Promise((_, r) => (reject = r)))}>new</button>
<button on:click={() => reject('oops')}>reject</button>
<button on:click={() => value++}>inc</button>
<output>{#await promise}<i>pending</i>{:then v}<b>{v}</b>{:catch e}<s>{e}</s>{/await}</output>
<p>{#await value then v}<b>{v}</b>{/await}</p>
