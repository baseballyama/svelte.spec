<script lang="ts">
	let x = $state(NaN);
	$effect(() => {
		console.log('run ' + x);
	});
</script>

<button onclick={() => (x = NaN)}>nan</button>
