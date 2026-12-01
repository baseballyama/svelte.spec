<script>
	const a = new Promise(() => {});
	const b = new Promise(() => {});
	let promise = $state(a);

	function log() {
		console.log('pending');
		return 'pending';
	}
</script>

<button onclick={() => (promise = promise === a ? b : a)}>switch</button>
<output>{#await promise}<i>{log()}</i>{:then v}<b>{v}</b>{/await}</output>
