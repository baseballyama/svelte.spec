<script>
	let count = $state(0);
	let seen = $state('');
</script>

<button onclick={() => { count = 5; seen = String(count); }}>set</button>
<output>{seen}</output>
