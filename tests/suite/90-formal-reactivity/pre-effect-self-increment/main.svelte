<script lang="ts">
	let count = $state(3);
	$effect.pre(() => {
		if (count < 3) count++;
	});
	$effect(() => {
		console.log('user ' + count);
	});
</script>

<button onclick={() => (count = 0)}>reset</button>
