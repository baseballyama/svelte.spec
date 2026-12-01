<script>
	let reject;
	const promise = new Promise((_, r) => (reject = r));
</script>

<button onclick={() => reject(new Error('oops'))}>reject</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{:catch error}<s>{error.message}</s>{/await}</output>
