<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:a let:b let:c let:name={n}>[{a}|{b}|{c}|{n}]</Child>
