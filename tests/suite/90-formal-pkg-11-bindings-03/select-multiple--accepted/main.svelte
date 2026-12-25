<script>
	let v = $state();
</script>

<select multiple bind:value={v}></select>
<select multiple="false" bind:value={v}></select>
<select multiple="" bind:focused={v}></select>
<select multiple={v} bind:this={v}></select>
<input type="file" multiple={v} bind:files={v} />
