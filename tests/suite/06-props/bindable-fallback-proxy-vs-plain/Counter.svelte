<script>
	let { object = $bindable({ count: 0 }), non_bindable = { count: 0 }, list = $bindable([]) } = $props();
</script>

<button onclick={() => (object.count += 1)}>mutate: {object.count}</button>
<button onclick={() => (object = { count: object.count + 1 })}>reassign: {object.count}</button>
<button onclick={() => (non_bindable.count += 1)}>mutate: {non_bindable.count}</button>
<button onclick={() => (non_bindable = { count: non_bindable.count + 1 })}>reassign: {non_bindable.count}</button>
<button onclick={() => list.push(list.length)}>push: {list.join(',')}</button>
