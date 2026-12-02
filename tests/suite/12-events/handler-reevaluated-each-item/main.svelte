<script>
	let items = $state([{ fn: () => console.log('a1') }, { fn: () => console.log('b1') }]);
	const handlers = $state([() => console.log('h0'), () => console.log('h1')]);
</script>

{#each items as item, i}
	<button class="item" onclick={item.fn}>item</button>
	<p onping={handlers[i]}></p>
{/each}
<button class="change" onclick={() => { items[0].fn = () => console.log('a2'); items[1] = { fn: () => console.log('b2') }; handlers[1] = () => console.log('h1 new'); }}>change</button>
