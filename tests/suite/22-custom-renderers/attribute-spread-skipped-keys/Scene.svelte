<svelte:options customRenderer="./renderer.js" />
<script>
	const props = { OnFoo: 1, ONbar: 2, $$x: 3, onlyText: 'str', normal: 5 };
</script>
<box {...props} OnStatic={1}></box>
<g Onfoo={2} ONX={3}></g>
