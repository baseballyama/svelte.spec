<script>
	let v = $state();
	let contenteditable = $state('a');
</script>

<div bind:textContent={v} {contenteditable}></div>
