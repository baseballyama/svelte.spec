<script>
	let a = $state(0);
	a = 1;
	let { b = a } = $props();
</script>
<p>{b}</p>
