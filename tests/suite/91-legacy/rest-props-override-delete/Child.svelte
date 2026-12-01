<script>
	export let a;
</script>

<p>{a} {JSON.stringify($$restProps)} {JSON.stringify($$props)}</p>
<button on:click={() => ($$restProps.b = 'local')}>set</button>
<button on:click={() => delete $$restProps.c}>del</button>
