<script>
	const values = ['', null, undefined, false, 0];
	function action(node) {
		console.log('action ' + node.nodeName);
	}
	function attachment(node) {
		console.log('attach ' + node.nodeName);
	}
</script>

{#each values as value}
	<svelte:element this={value} class="x" onclick={() => {}} use:action {@attach attachment}>content</svelte:element>
{/each}
<p>end</p>
