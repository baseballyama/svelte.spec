<script>
	import { on } from 'svelte/events';
	let section;
	$effect(() => on(section, 'click', () => console.log('on section')));
</script>

<div onclick={() => console.log('div onclick')}>
	<section bind:this={section}>
		<button
			onclick={() => {
				console.log('button onclick');
				throw Object.assign(new Error('button'), { code: 'event_test_button_error' });
			}}>x</button
		>
	</section>
</div>
