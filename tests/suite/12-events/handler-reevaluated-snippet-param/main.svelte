<script>
	let fn = $state(() => console.log('first'));
</script>

{#snippet btn(handler)}
	<button class="s" onclick={handler}>s</button>
	<p onping={handler}></p>
{/snippet}

{@render btn(fn)}
<button class="change" onclick={() => (fn = () => console.log('second'))}>change</button>
