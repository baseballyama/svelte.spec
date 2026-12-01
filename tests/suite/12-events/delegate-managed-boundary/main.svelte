<script>
	import { on } from 'svelte/events';
	let section;
	$effect(() => on(section, 'click', () => console.log('on section')));
</script>

<div onclick={() => console.log('div onclick')}>
	<section bind:this={section}>
		<button onclick={() => console.log('button onclick')}>x</button>
	</section>
</div>
