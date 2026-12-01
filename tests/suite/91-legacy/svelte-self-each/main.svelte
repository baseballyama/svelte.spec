<script>
	export let node = { name: 'root', children: [{ name: 'a', children: [] }, { name: 'b', children: [{ name: 'c', children: [] }] }] };
</script>

<li>{node.name}<ul>{#each node.children as child}<svelte:self node={child} />{/each}</ul></li>
