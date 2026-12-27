<script>
	import Inner from './Inner.svelte';
	import Item from './Item.svelte';
	let { a, b, c } = $props();
</script>

{#if a}<p><Inner a={b}></Inner></p>{/if}{#if c}<ul><Item a={b}></Item></ul><tbody><Item a={b}></Item></tbody>{/if}<Inner a={b}></Inner>
