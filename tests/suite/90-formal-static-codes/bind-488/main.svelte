<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable="true" bind:innerWidth={v}></div>
