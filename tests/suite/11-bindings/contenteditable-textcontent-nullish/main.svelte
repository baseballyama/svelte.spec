<script>
	let text = $state();
	let html = $state(null);
</script>

<div contenteditable bind:textContent={text}>initial <b>text</b></div>
<p contenteditable bind:innerHTML={html}><i>child</i></p>
<output>{text}|{html}</output>
