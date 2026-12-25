<script>
	let v = $state('bound');
	let n = $state(null);
	let no = $state(false);
	let yes = $state(true);
	let xs = $state(['a']);
	let s = $state({ value: 'spread', title: 't' });
	let c = $state({ checked: true, type: 'checkbox' });
	let o = $state({ open: true });
</script>

<input {...s} bind:value={v} />
<input {...s} id="n" bind:value={n} />
<input {...c} type="checkbox" bind:checked={no} />
<input {...c} type="checkbox" value="b" bind:group={xs} />
<input {...c} type="checkbox" bind:checked={n} />
<details {...o} bind:open={no}></details>
<select {...s} bind:value={v}><option>spread</option><option>bound</option></select>
