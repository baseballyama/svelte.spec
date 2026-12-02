<script>
	let list = $state();
	let count = $state(0);
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => (list = undefined)}>undefined</button>
<button onclick={() => (list = null)}>null</button>
<button onclick={() => (list = [])}>empty</button>
<button onclick={() => (list = [1, 2, 3])}>list</button>
<ul>{#each list as a}<li>{a}</li>{:else}<li>count = <span>{count}</span></li>{/each}</ul>
