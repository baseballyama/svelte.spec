<script>
	let v = $state();
	let o = $state({ x: 1 });
</script>

<input type="file" bind:files={v} />
<input bind:files={v} type=file />
<input {...o} type='file' bind:files={v} />
<input type="fil&#101;" bind:files={v} />
