<svelte:options customRenderer="./renderer.js" />
<script>
	let props = $state({ fooBar: 1, 'data-x': 'x', obj: { a: 1 } });
	export function update() { props = { fooBar: 2 }; }
</script>
<box {...props} Static="s"></box>
