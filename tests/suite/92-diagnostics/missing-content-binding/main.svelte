<script>
	let text = $state('');
</script>

<h1 contenteditable bind:innerText={text}></h1>
<h2 contenteditable bind:textContent={text}></h2>
<h3 contenteditable bind:innerHTML={text}></h3>
