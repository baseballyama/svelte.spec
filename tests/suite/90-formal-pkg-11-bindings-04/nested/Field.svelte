<script>
	let { value } = $props();
</script>

<input bind:value={value} /><input type="radio" value="a" bind:group={value} /><textarea bind:value={value}>child</textarea>{#if value}<p contenteditable="true" bind:textContent={value}>child</p>{:else}<p contenteditable="true" bind:innerHTML={value}>falsy</p>{/if}<select bind:value={value}><option>a</option><option value={0}>zero</option></select>
