<script>
	export let obj;
</script>

<button on:click={() => (obj.a.n += 1)}>{obj.a.n}</button>
<span>{JSON.stringify(obj)}</span>
