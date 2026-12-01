<script>
	let resolve;
	let promise = $state(Promise.resolve(1));
</script>

<button onclick={() => (promise = new Promise((r) => (resolve = r)))}>new</button>
<button onclick={() => resolve(2)}>resolve</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{/await}</output>
