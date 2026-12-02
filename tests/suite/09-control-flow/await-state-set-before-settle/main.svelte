<script>
	let promise = $state();
	let answer = $state();
</script>

<button onclick={() => (promise = Promise.resolve().then(() => (answer = 42)))}>go</button>
{#if promise}{#await promise}<p>wait</p>{:then}<p>answer {answer}</p>{:catch}<p>odd</p>{/await}{/if}
