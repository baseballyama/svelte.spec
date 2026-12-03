<script>
	const a = 1, b = 2, c = 3;
	let content = $state(['a ', 'b ', 'c ']);
</script>

<p>{a} {@html b} {c}</p>
<div>before</div>
<br />
<span>{#each content as item}{@html item}{/each}</span>
<div>after</div>
<button onclick={() => (content = ['x ', 'y '])}>change</button>
