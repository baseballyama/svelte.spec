<script module>
	let state = $state('a');
	let derived = $state.raw('b');
</script>

<script>
	let value = $state('x');
	let twice = $derived(value + state);
</script>

<p>{value}</p>
<p>{twice} {derived}</p>
