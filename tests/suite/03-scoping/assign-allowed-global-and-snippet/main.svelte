<script>
	let a = $state(0);
	function g() {
		undeclaredGlobal = 1;
	}
</script>

{#snippet s()}x{/snippet}
<button onclick={() => (s = null)}>{a}</button>
<button onclick={g}>g</button>
