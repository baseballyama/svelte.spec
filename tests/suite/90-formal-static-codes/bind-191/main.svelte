<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable="true" bind:innerText={v}></div>
