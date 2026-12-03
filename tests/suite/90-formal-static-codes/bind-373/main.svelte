<script>
	let { x } = $props();
	let v = $state();
</script>

<svelte:document bind:playbackRate={v} />
