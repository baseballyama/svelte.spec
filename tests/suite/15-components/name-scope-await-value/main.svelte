<script>
	export let Foo;
	const p = import('./Child.svelte').then((m) => m.default);
</script>

{#await p then Foo}<Foo />{/await}
