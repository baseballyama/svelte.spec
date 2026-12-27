<script>
	import Child from './Child.svelte';
</script>

<Child><svelte:fragment slot="x" let:slot={s} let:name={n} let:a>[{s}|{n}|{a}]</svelte:fragment></Child>
