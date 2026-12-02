<script>
	let items = $state(['a', 'b']);
	const els = {};
	export function get(name) {
		return els[name];
	}
</script>

{#each items as item (item)}
	<audio bind:this={els[item]} onplay={() => console.log('play', item)} onclick={() => console.log('click', item)}></audio>
{/each}
<button onclick={() => (items = ['b'])}>remove a</button>
