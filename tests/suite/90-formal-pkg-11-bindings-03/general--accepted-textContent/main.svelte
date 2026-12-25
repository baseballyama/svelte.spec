<script>
	let v = $state();
</script>

<div contenteditable bind:textContent={v}></div>
<my-element contenteditable bind:textContent={v}></my-element>
