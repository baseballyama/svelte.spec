<script>
	let index = 0;
	function a(node) {
		node.textContent = String(index);
		console.log(index++);
	}
</script>

{#if true}
	<p use:a></p>
{/if}

<p use:a></p>

{#each { length: 3 } as _}
	<div>
		<p use:a></p>
	</div>
{/each}
