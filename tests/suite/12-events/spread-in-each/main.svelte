<script>
	let items = $state([
		{ id: 1, onclick: () => console.log('a1'), onping: () => console.log('pa1') },
		{ id: 2, onclick: () => console.log('b1'), onping: () => console.log('pb1') }
	]);
</script>

{#each items as { id, ...rest } (id)}
	<button class="item" {...rest}>{id}</button>
{/each}
<button class="change" onclick={() => (items = [{ id: 2, onclick: () => console.log('b2'), onping: null }, { id: 1, onclick: undefined, onping: () => console.log('pa2') }])}>change</button>
