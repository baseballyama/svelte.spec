<script>
	let v = $state();
</script>

<div contenteditable bind:innerHTML={v}></div>
<div contenteditable="false" bind:innerText={v}></div>
<div bind:textContent={v} contenteditable=""></div>
<svelte:element this="p" contenteditable="plaintext-only" bind:innerHTML={v} />
<input type="text" contenteditable="true" bind:innerHTML={v} />
<select multiple contenteditable="true" bind:innerHTML={v}></select>
