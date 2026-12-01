<script>
	let bad = $state('not a function');
</script>

<button onclick={bad}>x</button>
<button onclick={() => (bad = 42)}>change</button>
