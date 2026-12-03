<script lang="ts">
	let x = $state(1);
	const d = $derived(x * 0);
	$effect(() => {
		console.log('run ' + Object.is(d, -0));
	});
</script>

<button onclick={() => (x = -1)}>neg</button>
<output>{Object.is(d, -0)}</output>
