<script>
	let n = 0;
	let runs = 0;
	let trigger = 0;
	$: trigger, runs++;
	$: console.log('runs', runs);
</script>

<button on:click={() => trigger++}>go</button>
<button on:click={() => (runs = 100)}>set</button>
