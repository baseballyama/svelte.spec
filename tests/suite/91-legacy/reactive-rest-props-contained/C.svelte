<script>
	export let a;
	$: console.log('rest ' + $$restProps.b);
	$: console.log('all ' + $$props.b);
</script>

{a}
