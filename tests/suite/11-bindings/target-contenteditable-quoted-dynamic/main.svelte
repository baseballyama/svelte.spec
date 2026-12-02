<script>
	let e = $state(true);
	let text = $state('');
</script>

<div contenteditable="{e}" bind:textContent={text}></div>
