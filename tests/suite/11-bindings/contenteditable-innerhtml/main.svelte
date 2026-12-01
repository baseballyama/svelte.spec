<script>
	let html = $state('<b>bold</b> &amp; text');
</script>

<div contenteditable="true" bind:innerHTML={html}></div>
<button onclick={() => (html = 42)}>number</button>
<output>{html}</output>
