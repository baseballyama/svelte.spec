<script>
	import Outer from './Outer.svelte';
	import Inner from './Inner.svelte';
	let props = 'p';
	let fallback = 'f';
</script>

<Outer slotProps={props} defaultValue={fallback} let:slotProps>
	<Inner value={slotProps} />
</Outer>
<Outer slotProps={props} defaultValue={fallback}>
</Outer>
<button class="p" on:click={() => (props += '!')}>p</button>
<button class="f" on:click={() => (fallback += '?')}>f</button>
