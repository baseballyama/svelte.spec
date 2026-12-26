<script>
	let items = $state([{ id: 'a' }, { id: 'b' }]);
	let els = $state({});
</script>

{#each items as item (item.id)}
	<p bind:this={els[item.id]}>{item.id}</p>
{/each}
<button
	onclick={() => {
		els = {};
		items = [{ id: 'a' }, { id: 'b' }];
	}}>reload</button
>
<output>{els.a?.textContent} {els.b?.textContent}</output>
