<script>
	let items = [{ t: 'a' }, { t: 'b' }];
	let sel = items[0];
</script>

<select bind:value={sel}>{#each items as i}<option value={i}>{i.t}</option>{/each}</select>
<button on:click={() => (sel.t = 'z')}>a</button>
<button on:click={() => (items = items)}>b</button>
{#each items as i}<p>{i.t}</p>{/each}
<p>{sel.t}</p>
