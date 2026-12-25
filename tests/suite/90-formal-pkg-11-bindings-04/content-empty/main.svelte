<script>
	let v = $state([]);
</script>

<div contenteditable="true" bind:textContent={v}>child</div>
<div contenteditable="true" bind:innerText={v}>child</div>
<div contenteditable="true" bind:innerHTML={v}>child</div>
<textarea bind:value={v}>child</textarea>
