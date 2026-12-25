<script>
	let { C } = $props();
	const d = $derived(1);
</script>

<C let:item={{ a: d }}><button onclick={() => console.log(d)}>{d}</button></C>
{d}
