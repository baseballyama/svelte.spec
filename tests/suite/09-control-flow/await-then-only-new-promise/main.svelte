<script>
	let resolve;
	let promise = $state(Promise.resolve('first'));
</script>

<button onclick={() => (promise = new Promise((r) => (resolve = r)))}>new</button>
<button onclick={() => resolve('second')}>resolve</button>
<output>{#await promise then v}<b>{v}</b>{/await}</output>
