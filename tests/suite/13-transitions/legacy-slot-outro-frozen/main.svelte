<script>
	import Nested from './Nested.svelte';

	let visible = true;
	let state = 'Foo';
	let slotProps = 'Foo';
	let props = 'Foo';
</script>

<button on:click={() => { visible = false; state = 'Bar'; slotProps = 'Bar'; }}>hide</button>
<button on:click={() => (props = 'Bar')}>props</button>
<button on:click={() => (visible = true)}>show</button>

<p>outside {state} {props} {slotProps}</p>
<Nested {visible} {slotProps} let:slotProps>
	inside {state} {props} {slotProps}
</Nested>
