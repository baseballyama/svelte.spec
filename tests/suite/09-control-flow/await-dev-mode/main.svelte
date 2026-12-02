<script>
	let resolve, reject;
	let promise = $state(new Promise((r) => (resolve = r)));
</script>

<button onclick={() => resolve('done')}>resolve</button>
<button onclick={() => (promise = new Promise((_, r) => (reject = r)))}>new</button>
<button onclick={() => reject(new Error('oops'))}>reject</button>
<output>{#await promise}<i>pending</i>{:then value}<b>{value}</b>{:catch error}<s>{error.message}</s>{/await}</output>
