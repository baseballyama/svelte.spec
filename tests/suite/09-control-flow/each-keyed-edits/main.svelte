<script>
	let items = $state([]);
</script>

<button onclick={() => (items = ['a', 'b', 'c', 'd', 'e'])}>fill</button>
<button onclick={() => items.unshift('x')}>unshift</button>
<button onclick={() => items.shift()}>shift</button>
<button onclick={() => items.push('y')}>push</button>
<button onclick={() => ([items[0], items[items.length - 1]] = [items[items.length - 1], items[0]])}>swap ends</button>
<button onclick={() => items.push(items.shift())}>rotate</button>
<button onclick={() => (items = [])}>clear</button>
<p>{#each items as item, i (item)}<span>{i}{item}</span>{/each}</p>
