<script>
	import { on } from 'svelte/events';
	let div;
	$effect(() => {
		const off = on(div, 'pointerdown', () => console.log('removed'));
		off();
		on(div, 'pointerup', () => console.log('kept'));
	});
</script>

<div bind:this={div}></div>
