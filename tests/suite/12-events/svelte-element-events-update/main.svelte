<script>
	let tag = $state('button');
	let handler = $state(() => console.log('first'));
</script>

<svelte:element this={tag} class="el" onclick={handler} onping={() => console.log('ping', tag)}></svelte:element>
<button class="tag" onclick={() => (tag = tag === 'button' ? 'div' : 'button')}>tag</button>
<button class="handler" onclick={() => (handler = () => console.log('second'))}>handler</button>
<button class="none" onclick={() => (tag = null)}>none</button>
