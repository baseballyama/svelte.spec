<script>
	let v = $state();
</script>

<select MULTIPLE={v} bind:value={v}></select>
<select multiple Multiple={v} {...{ multiple: v }} bind:value={v}></select>
<input TYPE bind:value={v} />
<input Type={v} type="checkbox" bind:checked={v} />
<input {...{ type: v }} bind:focused={v} />
<div ContentEditable={v} contenteditable bind:innerHTML={v}></div>
