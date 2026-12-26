<svelte:options customRenderer="./renderer.js" />
<script>
	let handler = $state.raw(null);
	export function set(value) { handler = value; }
</script>
<svelte:element this={'box'} onfoo={handler}></svelte:element>
