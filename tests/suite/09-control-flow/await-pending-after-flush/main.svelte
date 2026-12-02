<script>
	let promise = $state(Promise.resolve('a'));
</script>

<button onclick={() => (promise = new Promise((r) => setTimeout(() => r('later'), 20)))}>slow</button>
<output>{#await promise}<i>pending</i>{:then v}<b>{v}</b>{/await}</output>
