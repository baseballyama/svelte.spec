<script>
	let resolve;
	const promise = new Promise((r) => (resolve = r));
</script>

<button onclick={() => resolve('v')}>resolve</button>
<output>{#await promise}<i>pending</i>{:catch e}<s>{e}</s>{/await}</output>
