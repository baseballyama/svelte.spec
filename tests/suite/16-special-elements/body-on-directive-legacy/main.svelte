<script>
	let events = [];
</script>

<svelte:body on:mouseenter={() => (events = [...events, 'enter'])} on:mouseleave={() => (events = [...events, 'leave'])} />
<output>{events.join(',')}</output>
