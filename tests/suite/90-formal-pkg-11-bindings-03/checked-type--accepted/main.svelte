<script>
	let v = $state();
	let o = $state({ x: 1 });
</script>

<input type="checkbox" bind:checked={v} />
<input bind:checked={v} type=checkbox />
<input {...o} type='checkbox' bind:checked={v} />
<input type="ch&#101;ckbox" bind:checked={v} />
