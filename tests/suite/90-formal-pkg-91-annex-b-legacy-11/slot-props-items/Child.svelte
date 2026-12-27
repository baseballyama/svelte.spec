<script>
	let l = ['a', 'b'];
</script>

{#each l as x}<li><slot {x} /></li>{/each}<button onclick={() => { l = ['c', 'd', 'e'] }}>x</button>
