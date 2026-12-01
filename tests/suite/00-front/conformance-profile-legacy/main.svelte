<script>
	export let name = 'x';
	$: upper = name.toUpperCase();
</script>

<p>{upper}</p>
