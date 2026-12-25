<script>
	let n = $state(null);
	let u = $state(undefined);
	let d = $state(0);
	let s = $state({ defaultValue: '<b>' });
	let l = $state('\nd');
</script>

<textarea bind:value={u} defaultValue="text"></textarea>
<textarea defaultValue={d} bind:value={n}></textarea>
<textarea bind:value={n} {...s}></textarea>
<textarea bind:value={n} defaultValue={l}></textarea>
