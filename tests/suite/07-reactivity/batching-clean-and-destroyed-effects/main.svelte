<script>
	let count = $state(1);
	let show = $state(true);
	let parity = $derived(count % 2);
	let runs = $state(0);
	$effect(() => {
		console.log('parity ' + parity);
	});
	$effect(() => {
		console.log('runs ' + runs);
		if (runs === 1) runs = 2;
	});
</script>

{#if show}
	{(() => {
		$effect(() => {
			console.log('inner ' + count);
		});
		return 'inner';
	})()}
{/if}
<button
	onclick={() => {
		count = 3;
		show = false;
		runs = 1;
	}}>go</button
>
