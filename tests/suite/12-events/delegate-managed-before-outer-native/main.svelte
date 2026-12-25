<script>
	import { on } from 'svelte/events';
	let outer, middle;
	$effect(() => {
		const native = () => console.log('native outer');
		outer.addEventListener('click', native);
		const off = on(middle, 'click', () => console.log('managed middle'));
		return () => {
			outer.removeEventListener('click', native);
			off();
		};
	});
</script>

<div bind:this={outer} onclick={() => console.log('outer onclick')}>
	<div bind:this={middle} onclick={() => console.log('middle onclick')}>
		<button onclick={() => console.log('button onclick')}>x</button>
	</div>
</div>
