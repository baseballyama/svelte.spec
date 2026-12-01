<script>
	let v = $state('bound');
	let w = $state('bound');
	let c = $state(true);
	let s = $state({ value: 'spread' });
</script>

<input bind:value={v} {...s} />
<input {...s} bind:value={w} />
<input type="checkbox" {...{ checked: false }} bind:checked={c} />
<button onclick={() => (s = { value: 'spread2' })}>change</button>
<output>{v} {w} {c}</output>
