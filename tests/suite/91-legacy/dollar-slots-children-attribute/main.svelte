<script>
	import Child from "./Child.svelte";
</script>

{#snippet s()}S{/snippet}
<Child children={s} />
