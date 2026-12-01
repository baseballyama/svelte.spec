<script>
	let d = $state('x');
</script>

<button onclick={() => (d = 'y')}>go</button>
<input value="v" defaultValue={d} />
