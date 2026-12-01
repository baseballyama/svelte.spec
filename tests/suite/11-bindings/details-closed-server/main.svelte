<script>
	let open = $state(false);
	let html = $state('');
</script>

<details bind:open><summary>s</summary></details>
<div contenteditable bind:innerHTML={html}><i>child</i></div>
