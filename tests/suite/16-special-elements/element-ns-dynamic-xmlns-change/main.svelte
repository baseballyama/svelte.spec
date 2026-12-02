<script>
	let tag = $state('path');
	let xmlns = $state('http://www.w3.org/2000/svg');
</script>

<button onclick={() => { tag = 'div'; xmlns = null; }}>change</button>
<svg>
	<svelte:element this={tag} {xmlns} />
</svg>
