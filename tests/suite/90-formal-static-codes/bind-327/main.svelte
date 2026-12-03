<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable={x} bind:paused={v}></div>
