<script>
	import Child from './Child.svelte';
</script>

<Child let:slot={s} let:a>
	<p>{String(s)} {a}</p>
	<svelte:fragment slot="y" let:slot={t} let:c><span>{String(t)} {c}</span></svelte:fragment>
</Child>
