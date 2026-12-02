<script>
	let method = $state('instance');
	function submit() {
		console.log(method);
	}
	const methods = [{ method: 'item' }];
</script>

{#each methods as { method }}
	<button onclick={submit}>{method}</button>
{/each}
