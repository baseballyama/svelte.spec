<script>
	let text = $state('hello');
</script>

<div contenteditable bind:textContent={text}></div>
<button onclick={() => (text = null)}>null</button>
<output>{String(text)}</output>
