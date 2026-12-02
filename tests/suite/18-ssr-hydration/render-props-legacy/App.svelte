<script>
	export let name = 'fallback';
	export let count = 0;
	$: double = count * 2;
</script>

<p>{name} {count} {double} {$$props.extra ?? 'none'}</p>
