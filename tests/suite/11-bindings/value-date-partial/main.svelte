<script>
	let date = $state('2020-01-01');
</script>

<input type="date" bind:value={date} />
<button onclick={() => (date = null)}>null</button>
<button onclick={() => (date = undefined)}>undefined</button>
<button onclick={() => (date = '')}>empty</button>
<button onclick={() => (date = '2021-02-03')}>set</button>
