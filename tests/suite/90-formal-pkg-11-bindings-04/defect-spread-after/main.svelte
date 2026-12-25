<script>
	let v = $state('bound');
	let yes = $state(true);
	let xs = $state(['a']);
	let s = $state({ value: 'spread' });
	let c = $state({ checked: false, open: false });
</script>

<input bind:value={v} {...s} />
<input type="checkbox" bind:checked={yes} {...c} />
<input type="checkbox" value="a" bind:group={xs} {...c} />
<details bind:open={yes} {...c}></details>
