<script>
	let items = $state([{ name: 'a' }, { name: 'b' }]);
	let index = $state(0);
	let selected = $derived(items[index]);
</script>

<button onclick={() => (selected.name += '!')}>mutate</button>
<button onclick={() => index++}>next</button>
<output>{items.map((i) => i.name).join(',')}</output>
