<svelte:options customRenderer="./renderer.js" />
<script>
	let which = $state('a');
	const a = () => console.log('a');
	const b = () => console.log('b');
	export function swap() { which = 'b'; }
</script>
<box onclick={which === 'a' ? a : b}></box>
<box {...{ onclick: which === 'a' ? a : b }}></box>
