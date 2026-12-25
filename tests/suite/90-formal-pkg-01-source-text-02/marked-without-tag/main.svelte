<script>
	export let x = 0;
	$: console.debug(x);
</script>

{x}{$$props.a}
