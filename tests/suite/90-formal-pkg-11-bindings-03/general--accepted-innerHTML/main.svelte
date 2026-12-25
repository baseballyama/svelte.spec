<script>
	let v = $state();
</script>

<div contenteditable bind:innerHTML={v}></div>
<my-element contenteditable bind:innerHTML={v}></my-element>
