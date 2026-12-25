<script>
	let el = $state();
	const t = () => ({ duration: 0 });
	const x = 'X', y = 'Y', yes = true, o = { title: 'T', 'data-s': 'S' }, noop = () => {};
</script>

<p class:k={yes} style:color="red" use:noop bind:this={el} on:click={noop} transition:t></p><p in:t out:t x:a="1" usex:b="2" clas:c="3" classs:d='4' :e=5 xon:f={x} usE:g></p>
