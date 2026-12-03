<svelte:options customRenderer="./renderer.js" />
<script>
	let tag = $state('input');
	export function change() { tag = 'field'; }
	/** gives the object element a focus method, so that a DOM-style autofocus would be observable */
	const focusable = (node) => { node.focus = () => console.log('focus', node.name); };
</script>
<svelte:element this={tag} autofocus value="test" {@attach focusable} />
<input autofocus value="plain" {@attach focusable} />
