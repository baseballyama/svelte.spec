<script>
	let resolve;
	const promise = new Promise((r) => (resolve = r));
</script>

<button onclick={() => resolve('done')}>resolve</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{:catch error}<s>{error}</s>{/await}</output>
