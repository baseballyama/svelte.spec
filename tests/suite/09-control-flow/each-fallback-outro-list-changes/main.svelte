<script>
	let items = $state([]);
	const slow = () => ({ duration: 100 });
</script>

<button onclick={() => (items = ['a'])}>one</button>
<button onclick={() => (items = ['a', 'b'])}>two</button>
<div>{#each items as item (item)}<p>{item}</p>{:else}<p id="empty" out:slow>empty</p>{/each}<hr /></div>
