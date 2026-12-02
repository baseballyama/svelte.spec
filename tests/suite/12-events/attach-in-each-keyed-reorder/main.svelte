<script>
	let items = $state(['a', 'b', 'c']);
</script>

{#each items as item, i (item)}
	<button class="item" onclick={() => console.log('click', item, i)} onping={() => console.log('ping', item)}>{item}</button>
{/each}
<button class="shuffle" onclick={() => (items = ['c', 'a'])}>shuffle</button>
<button class="add" onclick={() => items.push('d')}>add</button>
