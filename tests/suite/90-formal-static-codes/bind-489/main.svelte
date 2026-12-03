<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable={x} bind:innerWidth={v}></div>
