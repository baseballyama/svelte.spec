<script>
	let text = $state('<b>not bold</b>');
</script>

<div contenteditable bind:textContent={text}>child</div>
<output>{text}</output>
