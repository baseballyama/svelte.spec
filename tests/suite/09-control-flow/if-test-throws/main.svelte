<script>
	let n = $state(0);
	function test() {
		if (n === 1) throw new Error('bad test');
		return n;
	}
</script>

<button onclick={() => n++}>next</button>
<svelte:boundary>
	<output>{#if test()}yes{:else}no{/if}</output>
	{#snippet failed(error)}<p>{error.message}</p>{/snippet}
</svelte:boundary>
