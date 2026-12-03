<script>
	let { x } = $props();
	let v = $state();
</script>

<div contenteditable bind:indeterminate={v}></div>
