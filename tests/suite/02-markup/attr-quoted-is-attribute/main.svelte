<svelte:options runes />
<script>
	let foo = $state('x');
</script>

<!-- svelte-ignore attribute_avoid_is -->
<div is="x-div" title="{foo}" data-a="a{foo}"></div>
