<svelte:options customRenderer="./renderer.js" />
<script>
	let show = $state(true);
	export function hide() { show = false; }
	function action(node, param) { console.log('action', node.name, param); return { destroy() { console.log('destroy'); } }; }
	function attachment(node) { console.log('attach', node.name); return () => console.log('detach'); }
</script>
{#if show}<box use:action={1} {@attach attachment}></box>{/if}
