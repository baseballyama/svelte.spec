<script>
	let zero = $state(0);
	let no = $state(false);
	let empty = $state('');
	let tag = $state('<b>x</b>');
</script>

<div contenteditable bind:textContent={zero}>child</div>
<div contenteditable bind:innerText={no}>child</div>
<div contenteditable bind:textContent={empty}>child</div>
<div contenteditable bind:innerHTML={zero}>child</div>
<div contenteditable bind:innerHTML={no}>child</div>
<div contenteditable bind:innerHTML={empty}>child</div>
<div contenteditable bind:textContent={tag}>child</div>
<div contenteditable bind:innerHTML={tag}>child</div>
