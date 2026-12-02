<script>
	let a = $state(true);
	let b = $state(false);
</script>

<button onclick={() => (a = false)}>a</button>
<button onclick={() => (b = true)}>b</button>
{#if a || b}<p>shown</p>{:else}<p>hidden</p>{/if}
