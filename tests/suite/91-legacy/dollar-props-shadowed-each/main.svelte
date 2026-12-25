<script>
	export let a;
</script>

{#each [{ a: 'inner' }] as $$props}<p>{a} {$$props.a}</p>{/each}
<p>{$$props.a}</p>
