<script>
	let v = $state();
</script>

<div contenteditable bind:innerText={v}></div>
<my-element contenteditable bind:innerText={v}></my-element>
