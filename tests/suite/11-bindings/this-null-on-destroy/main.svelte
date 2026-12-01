<script>
	let el = $state('unset');
	let show = $state(true);
</script>

{#if show}
	<p bind:this={el}>hi</p>
{/if}
<button onclick={() => (show = !show)}>toggle</button>
<output>{el === null ? 'null' : typeof el === 'string' ? el : el.tagName}</output>
