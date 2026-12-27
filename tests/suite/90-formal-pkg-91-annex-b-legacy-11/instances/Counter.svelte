<script>
	export let label = undefined;
	let n = 0;
</script>

<i>{label}{n}<button onclick={() => { n += 1 }}>+</button></i>
