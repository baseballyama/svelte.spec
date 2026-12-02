<script>
	let structured = $state({
		handler() {
			console.log('first');
		}
	});
</script>

{#if structured}
	{@const { handler } = structured}
	<button class="arrow" onclick={() => handler()}>arrow</button>
	<button class="direct" onclick={handler}>direct</button>
{/if}
<button class="change" onclick={() => (structured = { handler: () => console.log('second') })}>change</button>
