<script lang="ts">
	let x = $state(0);
	let runs = $state(0);
	$effect(() => {
		x;
		runs = untrackRuns() + 1;
	});
	let count = 0;
	function untrackRuns() {
		return count++;
	}
</script>

<button onclick={() => (x = -0)}>neg</button>
<output>{Object.is(x, -0)} {runs}</output>
