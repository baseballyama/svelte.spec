<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable="true" bind:contentRect={v}></div>
