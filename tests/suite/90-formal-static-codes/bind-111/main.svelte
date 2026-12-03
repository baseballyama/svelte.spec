<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable={x} bind:indeterminate={v}></div>
