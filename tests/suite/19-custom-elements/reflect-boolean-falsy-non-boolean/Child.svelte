<svelte:options customElement={{ tag: 'ce-t-reflect-boolean-falsy', props: { on: { reflect: true, type: 'Boolean' } } }} />

<script>
	let { on = false } = $props();
</script>

<button class="zero" onclick={() => (on = 0)}>zero</button>
<button class="empty" onclick={() => (on = '')}>empty</button>
<button class="nan" onclick={() => (on = NaN)}>nan</button>
<button class="null" onclick={() => (on = null)}>null</button>
<button class="undefined" onclick={() => (on = undefined)}>undefined</button>
<p>{typeof on}</p>
