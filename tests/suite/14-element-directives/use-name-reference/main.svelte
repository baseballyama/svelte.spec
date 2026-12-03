<svelte:options runes={false} />

<script>
	export let action;
	export let actions;
</script>

<div use:action></div>
<div use:actions.tooltip></div>
