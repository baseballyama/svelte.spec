<script>
	let show = $state(true);
	let time = $state(0);
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<audio
		bind:currentTime={() => time,
		(t) => {
			console.log('set', t);
			time = t;
		}}
	></audio>
{/if}
