<script>
	import Child from './Child.svelte';
</script>

<Child let:a let:b={c} let:name={n} let:none>[{a}|{c}|{n}|{none}]<svelte:fragment slot="x" let:a let:name={n} let:slot={s}>[{a}|{n}|{s}]</svelte:fragment></Child>
