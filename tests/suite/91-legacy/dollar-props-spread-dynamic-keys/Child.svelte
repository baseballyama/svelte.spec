<script>
	export let a;
</script>

<p>{a} {Object.keys($$props).sort().join(',')} {Object.keys($$restProps).sort().join(',')}</p>
